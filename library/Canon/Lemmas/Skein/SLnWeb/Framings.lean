/-
The framing of a web as a vector field, and webs that differ only in it.
-/
import Canon.Lemmas.Skein.SLnWeb.WebOrders

/-!
# The framing of a web as a vector field

A web of the library records its framing up to positive factors and multiples of the velocity.  Here
it is recorded as it is, and two framings that differ in this way are joined by a family of webs.

## Main definitions

* `Skein.webPoints c e`: the points of a web with their positive tangent vectors and the framing.
* `Skein.freeFraming A`: framings up to positive factors and multiples of the tangent vectors.

## Main results

* `Skein.freeFraming_webPoints`: this gives the oriented framed points of the web.
* `Skein.IsWebParam.exists_family_of_frames_eq`: a framing can be moved into another one with the
  same oriented framed points.
-/

open scoped Manifold ContDiff Topology
open Set Bundle

noncomputable section

namespace Skein

section Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F G : ℝ → TangentBundle J M} {s : Set ℝ} {φ : ℝ → ℝ}

/-- The points of the framed curve `F` on the set `s` of times, with the positive tangent vectors
and the framing there. -/
def curvePoints (F : ℝ → TangentBundle J M) (s : Set ℝ) : Set (TangentPair J M) :=
  {x | ∃ t ∈ s, ∃ a : ℝ, 0 < a ∧ x = ⟨(F t).proj, a • curveVelocity F s t, (F t).2⟩}

/-- The pairs of tangent vectors of `A`, with the second one up to a positive factor and a multiple
of the first one. -/
def freeFraming (A : Set (TangentPair J M)) : Set (TangentPair J M) :=
  {x | ∃ w, ⟨x.1, x.2.1, w⟩ ∈ A ∧ ∃ b r : ℝ, 0 < b ∧ x.2.2 = b • w + r • x.2.1}

/-- The oriented framed points of a curve are its points, with the framing up to a positive factor
and a multiple of the velocity. -/
theorem freeFraming_curvePoints (F : ℝ → TangentBundle J M) (s : Set ℝ) :
    freeFraming (curvePoints F s) = framedPoints F s := by
  ext ⟨p, v, w⟩
  constructor
  · rintro ⟨w', ⟨t, ht, a, ha, h⟩, b, r, hb, hw⟩
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h)
    refine ⟨t, ht, a, b, r * a, ha, hb, ?_⟩
    rw [mul_smul]
    exact congrArg (fun w => (⟨(F t).proj, a • curveVelocity F s t, w⟩ : TangentPair J M)) hw
  · rintro ⟨t, ht, a, b, r, ha, hb, h⟩
    obtain ⟨rfl, h⟩ := Sigma.mk.inj h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h)
    refine ⟨(F t).2, ⟨t, ht, a, ha, rfl⟩, b, r / a, hb, ?_⟩
    show _ = b • (F t).2 + (r / a) • a • curveVelocity F s t
    rw [smul_smul, div_mul_cancel₀ _ ha.ne']

/-- The tangent vector that divides the way from `P` to the vector `Q` at the same point in the
ratio `u`. -/
def mixFraming (u : ℝ) (P Q : TangentBundle J M) : TangentBundle J M :=
  ⟨P.proj, (1 - u) • (show E from P.2) + u • (show E from Q.2)⟩

/-- At the beginning of the way there is the vector `P`. -/
theorem mixFraming_zero (P Q : TangentBundle J M) : mixFraming 0 P Q = P := by
  unfold mixFraming
  rw [sub_zero, one_smul, zero_smul, add_zero]

/-- Framings that move towards other ones are continuous. -/
theorem continuousOn_mixFraming [IsManifold J ∞ M] {X : Type*} [TopologicalSpace X]
    {f g : X → TangentBundle J M} {u : X → ℝ} {K : Set X} (hf : ContinuousOn f K)
    (hg : ContinuousOn g K) (hu : ContinuousOn u K) (hp : ∀ x ∈ K, (g x).proj = (f x).proj) :
    ContinuousOn (fun x => mixFraming (u x) (f x) (g x)) K := by
  have : IsManifold J 1 M := IsManifold.of_le (n := ∞) (by simp)
  have h1 : ∀ x ∈ K, (⟨(f x).proj, (g x).2⟩ : TangentBundle J M) = g x := fun x hx =>
    congrArg (fun p => (⟨p, (g x).2⟩ : TangentBundle J M)) (hp x hx).symm
  exact fun x hx => continuousWithinAt_fibre_combination (F := E) (V := TangentSpace J)
    (p := fun x => (f x).proj) (f := fun x => (f x).2) (g := fun x => (g x).2) (hf x hx)
    ((hg x hx).congr h1 (h1 x hx)) (continuousWithinAt_const.sub (hu x hx)) (hu x hx)

/-- A framing that moves towards that of a reparametrised curve changes by a positive factor and a
multiple of the velocity. -/
theorem IsReparametrisation.exists_mixFraming_eq (h : IsReparametrisation F G s φ) {t : ℝ}
    (ht : t ∈ s) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : ∃ b r : ℝ, 0 < b ∧
      @Eq E (mixFraming u (F t) (G (φ t))).2
        (b • (show E from (F t).2) + r • (show E from curveVelocity F s t)) := by
  obtain ⟨b, r, -, -, h⟩ := h.2.2.2.2
  refine ⟨1 - u + u * b t, u * r t, ?_, ?_⟩
  · rcases hu.1.eq_or_lt with rfl | hu0
    · norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hu.2) (mul_pos hu0 (h t ht).1)
  · show (1 - u) • (show E from (F t).2) + u • (show E from (G (φ t)).2) = _
    rw [(h t ht).2]
    module

/-- The oriented framed points do not change on the way. -/
theorem IsReparametrisation.framedPoints_mixFraming (h : IsReparametrisation F G s φ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    framedPoints (fun t => mixFraming u (F t) (G (φ t))) s = framedPoints F s := by
  have key : ∀ {p : M} {v w w' : E}, w = w' →
      (⟨p, v, w⟩ : TangentPair J M) = ⟨p, v, w'⟩ := by rintro p v w _ rfl; rfl
  ext x
  constructor
  · rintro ⟨t, ht, a, b, r, ha, hb, rfl⟩
    obtain ⟨β, ρ, hβ, h1⟩ := h.exists_mixFraming_eq ht hu
    have h2 : ∀ w v : E, b • (β • w + ρ • v) + r • v = (b * β) • w + (b * ρ + r) • v :=
      fun w v => by module
    exact ⟨t, ht, a, b * β, b * ρ + r, ha, mul_pos hb hβ, key ((congrArg (fun w : E => b • w +
      r • (show E from curveVelocity F s t)) h1).trans (h2 _ _))⟩
  · rintro ⟨t, ht, a, b, r, ha, hb, rfl⟩
    obtain ⟨β, ρ, hβ, h1⟩ := h.exists_mixFraming_eq ht hu
    have h2 : ∀ w v : E, b • w + r • v = (b / β) • (β • w + ρ • v) + (r - b / β * ρ) • v :=
      fun w v => by
        nth_rw 1 [← div_mul_cancel₀ b hβ.ne']
        module
    exact ⟨t, ht, a, b / β, r - b / β * ρ, ha, div_pos hb hβ, key ((h2 _ _).trans
      (congrArg (fun w : E => (b / β) • w + (r - b / β * ρ) •
        (show E from curveVelocity F s t)) h1).symm)⟩

/-- In the end the points are those of the other curve. -/
theorem IsReparametrisation.curvePoints_mixFraming (h : IsReparametrisation F G s φ) :
    curvePoints (fun t => mixFraming 1 (F t) (G (φ t))) s = curvePoints G s := by
  have key : ∀ t ∈ s, ∀ {a a' : ℝ}, a' = a * derivWithin φ s t →
      (⟨(F t).proj, a • curveVelocity F s t, (mixFraming 1 (F t) (G (φ t))).2⟩ : TangentPair J M) =
        ⟨(G (φ t)).proj, a' • curveVelocity G s (φ t), (G (φ t)).2⟩ := by
    rintro t ht a _ rfl
    have h1 : ∀ {p q : M} {v v' w w' : E}, p = q → v = v' → w = w' →
        (⟨p, v, w⟩ : TangentPair J M) = ⟨q, v', w'⟩ := by rintro p _ v _ w _ rfl rfl rfl; rfl
    have h2 : ∀ v w : E, (1 - 1 : ℝ) • v + (1 : ℝ) • w = w := fun v w => by module
    obtain ⟨h3, h4⟩ := h.2.2.2.1 t ht
    exact h1 h3.symm ((congrArg (a • · : E → E) h4).trans (smul_smul _ _ _)) (h2 _ _)
  ext x
  constructor
  · rintro ⟨t, ht, a, ha, rfl⟩
    exact ⟨φ t, h.2.1.1 ht, _, mul_pos ha (h.2.2.1 t ht), key t ht rfl⟩
  · rintro ⟨t', ht', a, ha, rfl⟩
    obtain ⟨t, ht, rfl⟩ := h.2.1.2 ht'
    exact ⟨t, ht, a / derivWithin φ s t, div_pos ha (h.2.2.1 t ht),
      (key t ht (div_mul_cancel₀ _ (h.2.2.1 t ht).ne').symm).symm⟩

end Curves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE nC' nE' : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {c' : Fin nC' → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e' : Fin nE' → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- The points of the circles `c` and the edges `e`, with the positive tangent vectors and the
framing there. -/
def webPoints (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :=
  (⋃ i, curvePoints (c i) univ) ∪ ⋃ j, curvePoints (e j) (Icc 0 1)

omit [IsManifold I ∞ S] in
/-- The oriented framed points of a web are its points, with the framing up to a positive factor and
a multiple of the velocity. -/
theorem freeFraming_webPoints : freeFraming (webPoints c e) = webFrames c e := by
  have h : ∀ {k : ℕ} (A : Fin k → Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))),
      freeFraming (⋃ i, A i) = ⋃ i, freeFraming (A i) := fun A => by
    ext x
    simp only [freeFraming, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨w, ⟨i, h⟩, h'⟩ => ⟨i, w, h, h'⟩, fun ⟨i, w, h, h'⟩ => ⟨w, ⟨i, h⟩, h'⟩⟩
  have h' : ∀ A B : Set (TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      freeFraming (A ∪ B) = freeFraming A ∪ freeFraming B := fun A B => by
    ext x
    exact ⟨fun ⟨w, h, h'⟩ => h.imp (fun h => ⟨w, h, h'⟩) fun h => ⟨w, h, h'⟩,
      fun h => h.elim (fun ⟨w, h, h'⟩ => ⟨w, .inl h, h'⟩) fun ⟨w, h, h'⟩ => ⟨w, .inr h, h'⟩⟩
  rw [webPoints, h', h, h]
  simp only [freeFraming_curvePoints]
  rfl

/-- A curve with the framing on the way is a framed curve. -/
theorem IsReparametrisation.isFramedCurve_mixFraming
    {F G : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Set ℝ} {φ : ℝ → ℝ}
    (h : IsReparametrisation F G s φ) (hF : IsFramedCurve F s) (hG : IsFramedCurve G s) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : IsFramedCurve (fun t => mixFraming u (F t) (G (φ t))) s := by
  refine ⟨hF.1, continuousOn_mixFraming hF.2.1 (hG.2.1.comp h.1.continuousOn h.2.1.1)
    continuousOn_const fun t ht => (h.2.2.2.1 t ht).1, fun t ht => ?_⟩
  obtain ⟨b, r, hb, h1⟩ := h.exists_mixFraming_eq ht hu
  have h2 : ∀ {v w w' : E × ℝ}, LinearIndependent ℝ ![v, w] → w' = b • w + r • v →
      LinearIndependent ℝ ![v, w'] := by
    rintro v w _ h rfl
    simpa [add_comm] using (LinearIndependent.pair_add_smul_add_smul_iff 1 0 r b).2
      ⟨h, by simpa using hb.ne'⟩
  exact h2 (hF.2.2 t ht) h1

/-- **A framing can be moved into another one** with which the web has the same oriented framed
points, through webs with the same ends. -/
theorem IsWebParam.exists_family_of_frames_eq [T2Space S] (h : IsWebParam n c e)
    (h' : IsWebParam n c' e') (hf : webFrames c e = webFrames c' e')
    (hv : webVertices e = webVertices e') :
    ∃ (C : ℝ → Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (F : ℝ → Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (C p.1 i p.2).proj) ∧
        Continuous fun p : ℝ × ℝ => C p.1 i p.2) ∧
      (∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × ℝ => (F p.1 j p.2).proj)
          (univ ×ˢ Icc 0 1) ∧
        ContinuousOn (fun p : ℝ × ℝ => F p.1 j p.2) (univ ×ˢ Icc 0 1)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, IsWebParam n (C u) (F u)) ∧ C 0 = c ∧ F 0 = e ∧
      webPoints (C 1) (F 1) = webPoints c' e' ∧
      ∀ u x, (endFrame (F u) x).proj = (endFrame e x).proj := by
  obtain ⟨σ, ρ, hσ, hρ, hend⟩ := h.exists_reparametrisation h' hf hv
  choose φ hφ hφ1 using hσ
  choose ψ hψ hψ0 hψ1 using hρ
  let C := fun (u : ℝ) i t => mixFraming u (c i t) (c' (σ i) (φ i t))
  let F := fun (u : ℝ) j t => mixFraming u (e j t) (e' (ρ j) (ψ j t))
  have ht : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  have hF : ∀ u x, endFrame (F u) x = mixFraming u (endFrame e x) (endFrame e' (ρ x.1, x.2)) :=
    fun u ⟨j, b⟩ => by
      have h1 : ψ j (endTime b) = endTime b := by cases b <;> simp [endTime, hψ0, hψ1]
      show mixFraming u (e j (endTime b)) (e' (ρ j) (ψ j (endTime b))) = _
      rw [h1]
      rfl
  have hloose : ∀ u ∈ Icc (0 : ℝ) 1, IsLooseWebParam n (C u) (F u) := fun u hu => by
    refine ⟨fun i => ⟨(hφ i).isFramedCurve_mixFraming (h.1 i).1 (h'.1 _).1 hu, fun t => ?_,
      (h.1 i).2.2⟩, fun j => ⟨(hψ j).isFramedCurve_mixFraming (h.2.1 j).1 (h'.2.1 _).1 hu,
        (h.2.1 j).2⟩, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun x hx => ?_, h.2.2.2.2.2.2.1,
      fun x hx => ⟨(h.2.2.2.2.2.2.2 x hx).1, fun y hy => ?_⟩⟩
    · show mixFraming u _ _ = mixFraming u _ _
      rw [(h.1 i).2.1, hφ1, (h'.1 _).2.1]
    · obtain ⟨r, hr, h1⟩ := h.2.2.2.2.2.1 x hx
      obtain ⟨r', hr', h2⟩ := h'.2.2.2.2.2.1 (ρ x.1, x.2) (by rwa [hend])
      refine ⟨(1 - u) * r + u * r', ?_, ?_⟩
      · rcases hu.1.eq_or_lt with rfl | hu0
        · simpa using hr
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) hr.le) (mul_pos hu0 hr')
      · have h3 : endFraming (F u) x =
            (1 - u) • endFraming e x + u • endFraming e' (ρ x.1, x.2) := by
          unfold endFraming
          rw [hF]
          rfl
        rw [h3, h1, h2]
        simp
    · have h1 := (h.2.2.2.2.2.2.2 x hx).2 y hy
      have h2 := (h'.2.2.2.2.2.2.2 (ρ x.1, x.2) (by rwa [hend])).2 (ρ y.1, y.2)
        (by rw [hend, hend]; exact hy)
      exact ⟨h1.1, by rw [hF, hF, h1.2.1, h2.2.1]⟩
  refine ⟨C, F, fun i => ⟨(contMDiffOn_univ.1 (h.1 i).1.1).comp contDiff_snd.contMDiff, ?_⟩,
    fun j => ⟨(h.2.1 j).1.1.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2, ?_⟩,
    fun u hu => (hloose u hu).isWebParam_of_frames_eq h ?_ rfl, ?_, ?_, ?_, fun u x => rfl⟩
  · exact continuousOn_univ.1 (continuousOn_mixFraming
      ((h.1 i).1.2.1.comp continuous_snd.continuousOn fun q _ => trivial)
      (((h'.1 _).1.2.1.comp (hφ i).1.continuousOn fun q _ => trivial).comp
        continuous_snd.continuousOn fun q _ => trivial)
      continuous_fst.continuousOn fun q _ => ((hφ i).2.2.2.1 q.2 trivial).1)
  · exact continuousOn_mixFraming
      ((h.2.1 j).1.2.1.comp continuous_snd.continuousOn fun q hq => hq.2)
      (((h'.2.1 _).1.2.1.comp (hψ j).1.continuousOn (hψ j).2.1.1).comp
        continuous_snd.continuousOn fun q hq => hq.2)
      continuous_fst.continuousOn fun q hq => ((hψ j).2.2.2.1 q.2 hq.2).1
  · exact congrArg₂ (· ∪ ·) (iUnion_congr fun i => (hφ i).framedPoints_mixFraming hu)
      (iUnion_congr fun j => (hψ j).framedPoints_mixFraming hu)
  · funext i t
    exact mixFraming_zero _ _
  · funext j t
    exact mixFraming_zero _ _
  · exact congrArg₂ (· ∪ ·) ((iUnion_congr fun i => (hφ i).curvePoints_mixFraming).trans
        (σ.surjective.iUnion_comp fun i => curvePoints (c' i) univ))
      ((iUnion_congr fun j => (hψ j).curvePoints_mixFraming).trans
        (ρ.surjective.iUnion_comp fun j => curvePoints (e' j) (Icc 0 1)))

end Skein

end
