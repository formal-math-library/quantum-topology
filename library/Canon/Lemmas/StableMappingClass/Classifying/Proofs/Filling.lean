/-
Filling families of diffeomorphisms from the contraction of loops.
-/
import Canon.Lemmas.StableMappingClass.Classifying.Proofs.Diffeomorphisms
import Canon.Lemmas.StableMappingClass.EarleEells.Move
import Canon.Lemmas.StableMappingClass.Gluing.Straighten
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Filling families of diffeomorphisms given on boundary hyperplanes

Families of diffeomorphisms given on the boundary hyperplanes of an extended simplex extend from
all but one hyperplane by the group law.  What is left on the last one is the identity on its own
boundary hyperplanes; pushing towards the barycentre turns it into a loop, and a contraction of
the loop gives the extension.  So contracting loops of the interior fills the simplices of families
in the class of the identity.

## Main results

* `StableMappingClass.Classifying.fillsDiffeoFamilies_of_loopsContract`
-/

open Set Filter Topology Function HigherBord StableMappingClass.EarleEells
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Classifying

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  (o : Manifold.Orientation (𝓡∂ 2) S) {l m : ℕ}

/-- A smooth family over a normed space of diffeomorphisms that are the identity near the boundary,
uniformly in the parameter. -/
structure IsFamilyOver {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : V → nearFixing o) : Prop where
  /-- The family is smooth. -/
  contMDiff : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, V)) (𝓡∂ 2) ∞
    fun w : S × V => (f w.2 : S ≃ₜ S) w.1
  /-- It is the identity near the boundary, uniformly in the parameter. -/
  near : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ v, ∀ᶠ w in 𝓝 (b, v), (f w.2 : S ≃ₜ S) w.1 = w.1

variable {o}
variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

omit [T2Space S] [CompactSpace S] in
/-- Reparametrisation by a smooth map. -/
theorem IsFamilyOver.comp {f : V → nearFixing o} (hf : IsFamilyOver o f) {σ : W → V}
    (hσ : ContDiff ℝ ∞ σ) : IsFamilyOver o (f ∘ σ) where
  contMDiff := hf.contMDiff.comp (contMDiff_fst.prodMk (hσ.contMDiff.comp contMDiff_snd))
  near b hb v :=
    ((continuous_fst.prodMk (hσ.continuous.comp continuous_snd) :
      Continuous fun w : S × W => (w.1, σ w.2)).continuousAt (x := (b, v))).eventually
      (hf.near b hb (σ v))

omit [T2Space S] [CompactSpace S] in
/-- Products of families. -/
theorem IsFamilyOver.mul {f g : V → nearFixing o} (hf : IsFamilyOver o f)
    (hg : IsFamilyOver o g) : IsFamilyOver o (f * g) where
  contMDiff := hf.contMDiff.comp (hg.contMDiff.prodMk contMDiff_snd)
  near b hb v := by
    filter_upwards [hf.near b hb v, hg.near b hb v] with w hfw hgw
    show (f w.2 : S ≃ₜ S) ((g w.2 : S ≃ₜ S) w.1) = w.1
    rw [hgw, hfw]

omit [T2Space S] [CompactSpace S] in
/-- A family over the extended simplex is one over the ambient space, and conversely. -/
theorem isDiffeoFamily_iff {f : ExtSimplex l → nearFixing o} :
    IsDiffeoFamily o f ↔ IsFamilyOver o fun v => f (simplexPoint v) := by
  refine ⟨fun h => ⟨h.contMDiff, fun b hb v => ?_⟩, fun h => ⟨h.contMDiff, fun b hb s => ?_⟩⟩
  · exact ((continuous_fst.prodMk (continuous_simplexPoint.comp continuous_snd) :
      Continuous fun w : S × (Fin (l + 1) → ℝ) => (w.1, simplexPoint w.2)).continuousAt
        (x := (b, v))).eventually (h.near b hb _)
  · have := ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd) :
      Continuous fun w : S × ExtSimplex l => (w.1, w.2.1)).continuousAt
        (x := (b, s))).eventually (h.near b hb s.1)
    simpa [simplexPoint_val] using this

/-- Families given on hyperplanes, none opposite to a given vertex, extend from them by the group
law. -/
theorem exists_eq_on_faces_mul {F : Finset (Fin (l + 1))} {g : ExtSimplex l → nearFixing o}
    (v : Fin (l + 1)) (hv : v ∉ F)
    (hF : ∀ i ∈ F, ∃ h : diffeoFamilies o l, ∀ s : ExtSimplex l, s.1 i = 0 → h.1 s = g s) :
    ∃ G : diffeoFamilies o l, ∀ i ∈ F, ∀ s : ExtSimplex l, s.1 i = 0 → G.1 s = g s := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | insert i F hi ih =>
    obtain ⟨G, hG'⟩ := ih (fun h => hv (Finset.mem_insert_of_mem h))
      fun j hj => hF j (Finset.mem_insert_of_mem hj)
    obtain ⟨h, hh'⟩ := hF i (Finset.mem_insert_self i F)
    have hvi : v ≠ i := fun e => hv (e ▸ Finset.mem_insert_self i F)
    let f : Fin (l + 1) → Fin (l + 1) := Function.update id i v
    have hfi : ∀ k, f k ≠ i := fun k => by
      rcases eq_or_ne k i with rfl | hk
      · simp [f, hvi]
      · simp [f, hk]
    refine ⟨G * ((pullbackFamily f G)⁻¹ * pullbackFamily f h), fun j hj s hs => ?_⟩
    show G.1 s * ((G.1 (ExtSimplex.map f s))⁻¹ * h.1 (ExtSimplex.map f s)) = g s
    rcases Finset.mem_insert.1 hj with rfl | hj
    · have e : ExtSimplex.map f s = s :=
        HigherBord.ExtSimplex.ext (ExtSimplex.pushforward_eq_self fun k hk => by
          have : k ≠ j := fun e => hk (e ▸ hs)
          simp [f, this])
      rw [e, mul_inv_cancel_left, hh' s hs]
    · have hjv : j ≠ v := fun e => hv (e ▸ Finset.mem_insert_of_mem hj)
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      have h0 : (ExtSimplex.map f s).1 j = 0 := by
        rw [ExtSimplex.map_val, ExtSimplex.pushforward_apply]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk' := (Finset.mem_filter.1 hk).2
        rcases eq_or_ne k i with rfl | hki
        · exact absurd (by simpa [f] using hk') (Ne.symm hjv)
        · rw [show k = j by simpa [f, hki] using hk']; exact hs
      rw [hh' _ (ExtSimplex.pushforward_apply_of_forall_ne s.1 hfi), hG' j hj _ h0, hG' j hj s hs,
        inv_mul_cancel, mul_one]

/-- A null-homotopy relative to the boundary hyperplanes gives a family on the next simplex. -/
theorem exists_cone (v : Fin (l + 2)) (h : diffeoFamilies o l)
    {H : ℝ × (Fin (l + 1) → ℝ) → nearFixing o} (hH : IsFamilyOver o H)
    (h0 : ∀ s : ExtSimplex l, H (0, s.1) = h.1 s) (h1 : ∀ t x, 1 / 2 ≤ t → H (t, x) = 1)
    (hbd : ∀ t (s : ExtSimplex l) k, s.1 k = 0 → H (t, s.1) = 1) :
    ∃ F : diffeoFamilies o (l + 1),
      (∀ j ≠ v, ∀ s : ExtSimplex (l + 1), s.1 j = 0 → F.1 s = 1) ∧
        ∀ s : ExtSimplex l, F.1 (ExtSimplex.map v.succAbove s) = h.1 s := by
  set χ : ℝ → ℝ := fun t => Real.smoothTransition (3 - 4 * t) with hχ
  set d : ℝ → ℝ := fun t => 1 - t * χ t with hd
  have hdpos : ∀ t, 0 < d t := by
    intro t
    have h1 := Real.smoothTransition.nonneg (3 - 4 * t)
    have h2 := Real.smoothTransition.le_one (3 - 4 * t)
    rcases le_or_gt (3 / 4) t with ht | ht
    · simp [hd, hχ, Real.smoothTransition.zero_of_nonpos (show 3 - 4 * t ≤ 0 by linarith)]
    · rcases le_or_gt t 0 with ht' | ht'
      · nlinarith [mul_nonpos_of_nonpos_of_nonneg ht' h1]
      · nlinarith [mul_le_of_le_one_right ht'.le h2]
  have hds : ContDiff ℝ ∞ d := contDiff_const.sub (contDiff_id.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))))
  set σ : (Fin (l + 2) → ℝ) → ℝ × (Fin (l + 1) → ℝ) :=
    fun x => (x v, fun k => (d (x v))⁻¹ * x (v.succAbove k)) with hσ
  have hσs : ContDiff ℝ ∞ σ := (contDiff_apply ℝ ℝ v).prodMk (contDiff_pi.2 fun k =>
    ((hds.comp (contDiff_apply ℝ ℝ v)).inv fun x => (hdpos _).ne').mul (contDiff_apply ℝ ℝ _))
  refine ⟨⟨fun s => H (σ s.1), isDiffeoFamily_iff.2
    (hH.comp (hσs.comp contDiff_simplexPoint))⟩, fun j hj s hs => ?_, fun s => ?_⟩
  · show H (σ s.1) = 1
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
    rcases le_or_gt (1 / 2) (s.1 v) with ht | ht
    · exact h1 _ _ ht
    · have hd1 : d (s.1 v) = 1 - s.1 v := by
        simp [hd, hχ, Real.smoothTransition.one_of_one_le (show 1 ≤ 3 - 4 * s.1 v by linarith)]
      refine hbd (s.1 v) ⟨fun k => (d (s.1 v))⁻¹ * s.1 (v.succAbove k), ?_⟩ k (by simp [hs])
      have := s.2
      rw [Fin.sum_univ_succAbove _ v] at this
      rw [← Finset.mul_sum, hd1, inv_mul_eq_one₀ (by linarith)]
      linarith
  · show H (σ _) = h.1 s
    have e : σ (ExtSimplex.map v.succAbove s).1 = (0, s.1) := by
      simp [hσ, hd, ExtSimplex.map_succAbove_val_self, ExtSimplex.map_succAbove_val_succAbove]
    rw [e, h0]

omit [T2Space S] [CompactSpace S] in
/-- The members of a family of moves supported off the boundary that ends at the identity are
diffeomorphisms that are the identity near the boundary. -/
theorem mem_nearFixing_of_homotopy {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : Move (𝓡∂ 2) (ℝ × P) S) {K : Set S} (hK : IsClosed K)
    (hKb : Disjoint K ((𝓡∂ 2).boundary S))
    (hFK : ∀ q, ∀ y ∉ K, F.toFun (q, y) = y) (hF1 : ∀ x y, F.toFun ((1, x), y) = y)
    (q : ℝ × P) :
    ({ toFun := fun y => F.toFun (q, y)
       invFun := fun y => F.invFun (q, y)
       left_inv := F.left_inv q
       right_inv := F.right_inv q
       continuous_toFun := F.contMDiff_toFun.continuous.comp (Continuous.prodMk_right q)
       continuous_invFun := F.contMDiff_invFun.continuous.comp (Continuous.prodMk_right q) } :
      S ≃ₜ S) ∈ nearFixing o := by
  have hc : ContMDiff (𝓡∂ 2) (𝓘(ℝ, ℝ × P).prod (𝓡∂ 2)) ∞ fun y : S => (q, y) :=
    contMDiff_const.prodMk contMDiff_id
  have hout : ∀ b ∈ (𝓡∂ 2).boundary S, ∀ᶠ y in 𝓝 b, F.toFun (q, y) = y := fun b hb => by
    filter_upwards [hK.isOpen_compl.mem_nhds fun hbK => Set.disjoint_left.1 hKb hbK hb]
      with y hy using hFK q y hy
  refine ⟨⟨⟨⟨F.contMDiff_toFun.comp hc, F.contMDiff_invFun.comp hc, ?_⟩,
    fun b hb => (hout b hb).self_of_nhds⟩, image_empty _⟩, hout⟩
  -- the stages of the path to the identity preserve the orientation
  set τ : ℝ → ℝ × P := fun u => (1 + u * (q.1 - 1), q.2) with hτ
  have hτs : ContDiff ℝ ∞ τ :=
    (contDiff_const.add (contDiff_id.mul contDiff_const)).prodMk contDiff_const
  have hτ1 : τ 1 = q := by simp [hτ]
  have hj : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞
      fun w : ℝ × S => F.toFun (τ w.1, w.2) :=
    F.contMDiff_toFun.comp ((hτs.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hp := Manifold.Orientation.preserves_of_family o (F := fun u y => F.toFun (τ u, y)) hj
    (fun u y => by
      let D : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S :=
        { toFun := fun y => F.toFun (τ u, y)
          invFun := fun y => F.invFun (τ u, y)
          left_inv := F.left_inv _
          right_inv := F.right_inv _
          contMDiff_toFun := F.contMDiff_toFun.comp (contMDiff_const.prodMk contMDiff_id)
          contMDiff_invFun := F.contMDiff_invFun.comp (contMDiff_const.prodMk contMDiff_id) }
      exact (D.mfderivToContinuousLinearEquiv (by simp) y).bijective)
    (by
      rw [show (fun y => F.toFun (τ 0, y)) = id from funext fun y => by simpa [hτ] using hF1 q.2 y]
      exact Manifold.Orientation.Preserves.id o) 1
  simpa [hτ1] using hp

variable {N : Type} [TopologicalSpace N] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type} [TopologicalSpace G] {J : ModelWithCorners ℝ E G} [ChartedSpace G N]

/-- A smooth family of self-maps of an extended simplex from the identity to a map onto a compact
part, keeping each boundary hyperplane, that at time one sends the points with a small coordinate
to the hyperplane of that coordinate. -/
theorem exists_push (n : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ push : ℝ → (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ,
      ContDiff ℝ ∞ (fun q : ℝ × (Fin (n + 2) → ℝ) => push q.1 q.2) ∧
      (∀ t x, ∑ k, push t x k = 1) ∧
      (∀ s : ExtSimplex (n + 1), ∀ t ≤ 0, push t s.1 = s.1) ∧
      (∀ t, 1 ≤ t → ∀ x, push t x = push 1 x) ∧
      ∀ t (s : ExtSimplex (n + 1)) k,
        (s.1 k = 0 ∨ (1 ≤ t ∧ s.1 k ≤ δ)) → push t s.1 k = 0 := by
  set L : ℝ := ((n + 2 : ℕ) : ℝ) with hL
  have hLpos : 0 < L := by positivity
  set δ : ℝ := 1 / (2 * L) with hδ
  set ψ : ℝ → ℝ → ℝ := fun a x => (1 - a) * x + a * expNegInvGlue (x - δ) with hψ
  set den : ℝ × (Fin (n + 2) → ℝ) → ℝ := fun q => ∑ k, ψ q.1 ((simplexPoint q.2).1 k) with hden
  set T : ℝ → ℝ := Real.smoothTransition with hT
  have hdenpos : ∀ a ∈ Icc (0 : ℝ) 1, ∀ s : ExtSimplex (n + 1), 0 < den (a, s.1) := by
    intro a ha s
    simp only [hden, hψ, simplexPoint_val, Finset.sum_add_distrib, ← Finset.mul_sum, s.2, mul_one]
    obtain ⟨k, hk⟩ : ∃ k, δ < s.1 k := by
      by_contra! hcon
      have : ∑ k, s.1 k ≤ ∑ _k : Fin (n + 2), δ := Finset.sum_le_sum fun k _ => hcon k
      rw [s.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hL, hδ] at this
      field_simp at this
      linarith
    have hpos : 0 < ∑ k, expNegInvGlue (s.1 k - δ) :=
      Finset.sum_pos' (fun k _ => expNegInvGlue.nonneg _)
        ⟨k, Finset.mem_univ k, expNegInvGlue.pos_of_pos (sub_pos.2 hk)⟩
    rcases ha.1.eq_or_lt with rfl | ha0
    · simp
    · nlinarith [ha.2]
  set push : ℝ → (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ) :=
    fun t x k => (den (T t, x))⁻¹ * ψ (T t) ((simplexPoint x).1 k) with hpush
  have hTI : ∀ t, T t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hpushsum : ∀ t x, ∑ k, push t x k = 1 := by
    intro t x
    simp only [hpush, ← Finset.mul_sum]
    refine inv_mul_cancel₀ ?_
    have := hdenpos _ (hTI t) (simplexPoint x)
    simp only [hden, simplexPoint_val] at this ⊢
    exact this.ne'
  have hpush0 : ∀ s : ExtSimplex (n + 1), ∀ t ≤ 0, push t s.1 = s.1 := by
    intro s t ht
    funext k
    simp [hpush, hden, hψ, hT, Real.smoothTransition.zero_of_nonpos ht, simplexPoint_val, s.2]
  have hpushzero : ∀ t (s : ExtSimplex (n + 1)) k,
      (s.1 k = 0 ∨ (1 ≤ t ∧ s.1 k ≤ δ)) → push t s.1 k = 0 := by
    intro t s k hk
    have hz : ∀ x ≤ δ, expNegInvGlue (x - δ) = 0 := fun x hx =>
      expNegInvGlue.zero_of_nonpos (by linarith)
    rcases hk with hk | ⟨ht, hk⟩
    · have hzero : expNegInvGlue (-δ) = 0 :=
        expNegInvGlue.zero_of_nonpos (neg_nonpos.2 (by positivity))
      simp [hpush, hψ, simplexPoint_val, hk, hzero]
    · simp [hpush, hψ, hT, Real.smoothTransition.one_of_one_le ht, simplexPoint_val, hz _ hk]
  have hpushs : ContDiff ℝ ∞ fun q : ℝ × (Fin (n + 2) → ℝ) => push q.1 q.2 := by
    have hc : ∀ k, ContDiff ℝ ∞
        fun q : ℝ × (Fin (n + 2) → ℝ) => ψ (T q.1) ((simplexPoint q.2).1 k) := fun k => by
      have ha : ContDiff ℝ ∞ fun q : ℝ × (Fin (n + 2) → ℝ) => T q.1 :=
        Real.smoothTransition.contDiff.comp contDiff_fst
      have hx : ContDiff ℝ ∞ fun q : ℝ × (Fin (n + 2) → ℝ) => (simplexPoint q.2).1 k :=
        (contDiff_apply ℝ ℝ k).comp (contDiff_simplexPoint.comp contDiff_snd)
      exact ((contDiff_const.sub ha).mul hx).add
        (ha.mul (expNegInvGlue.contDiff.comp (hx.sub contDiff_const)))
    refine contDiff_pi.2 fun k => ((ContDiff.sum fun i _ => hc i).inv fun q => ?_).mul (hc k)
    have := hdenpos _ (hTI q.1) (simplexPoint q.2)
    simp only [hden, simplexPoint_val] at this
    exact this.ne'
  exact ⟨δ, by positivity, push, hpushs, hpushsum, hpush0, fun t ht x => by
    simp [hpush, hT, Real.smoothTransition.one_of_one_le ht], hpushzero⟩

/-- A compactly supported family over a space of parameters contracts when loops of the interior
do, through families that are the identity for large parameters. -/
theorem exists_contraction {n : ℕ} {ι : N → S} (hinj : Injective ι)
    (hι : IsLocalDiffeomorph J (𝓡∂ 2) ∞ ι) (hrange : range ι = ((𝓡∂ 2).boundary S)ᶜ)
    (hloops : Move.LoopsContract J N) {k₀ : (Fin (n + 1) → ℝ) → nearFixing o}
    (hk₀f : IsFamilyOver o k₀) (hk₀i : IsFamilyOver o fun x => (k₀ x)⁻¹)
    {C : Set (Fin (n + 1) → ℝ)} (hCc : IsCompact C) (hCk : ∀ x ∉ C, k₀ x = 1) :
    ∃ (R : ℝ) (Fd : ℝ × (Fin (n + 1) → ℝ) → nearFixing o), IsFamilyOver o Fd ∧
      IsFamilyOver o (fun q => (Fd q)⁻¹) ∧ (∀ x, Fd (0, x) = k₀ x) ∧ (∀ x, Fd (1, x) = 1) ∧
      ∀ t x, R ≤ ‖x‖ → Fd (t, x) = 1 := by
  -- its support is a compact part of the interior
  set A : Set (S × (Fin (n + 1) → ℝ)) :=
    {w | w.2 ∈ C ∧ w ∈ closure {w | (k₀ w.2 : S ≃ₜ S) w.1 ≠ w.1}} with hA
  set K : Set S := Prod.fst '' A with hK
  have hKc : IsCompact K := ((isCompact_univ.prod hCc).of_isClosed_subset
    ((hCc.isClosed.preimage continuous_snd).inter isClosed_closure)
    fun w hw => ⟨trivial, hw.1⟩).image continuous_fst
  have hKint : K ⊆ range ι := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hrange]
    intro hb
    obtain ⟨U, hU, hUw⟩ := mem_nhds_iff.1 (hk₀f.near w.1 hb w.2)
    obtain ⟨z, hzU, hz⟩ := mem_closure_iff.1 hw.2 U hUw.1 hUw.2
    exact hz (hU hzU)
  have hKout : ∀ x, ∀ y ∉ K, (k₀ x : S ≃ₜ S) y = y := fun x y hy => by
    by_contra hne
    refine hy ⟨(y, x), ⟨by_contra fun hx => hne (by rw [hCk x hx]; rfl), subset_closure hne⟩, rfl⟩
  let fS : Move (𝓡∂ 2) (Fin (n + 1) → ℝ) S :=
    { toFun := fun q => (k₀ q.1 : S ≃ₜ S) q.2
      invFun := fun q => (k₀ q.1 : S ≃ₜ S).symm q.2
      contMDiff_toFun := hk₀f.contMDiff.comp (contMDiff_snd.prodMk contMDiff_fst)
      contMDiff_invFun := hk₀i.contMDiff.comp (contMDiff_snd.prodMk contMDiff_fst)
      left_inv := fun x y => (k₀ x : S ≃ₜ S).symm_apply_apply y
      right_inv := fun x y => (k₀ x : S ≃ₜ S).apply_symm_apply y
      exists_support := ⟨K, hKc, hKout⟩ }
  obtain ⟨fN, hfN, -⟩ := Move.exists_restrict hinj hι fS hKc hKint hKout
  obtain ⟨R₀, hR₀⟩ := hCc.isBounded.exists_norm_le
  have hloop : fN.IsLoop := ⟨R₀ + 1, fun x y hx => hinj (by
    have hxC : x ∉ C := fun hxC => by linarith [hR₀ x hxC]
    rw [hfN]
    show (k₀ x : S ≃ₜ S) (ι y) = ι y
    rw [hCk x hxC]
    rfl)⟩
  obtain ⟨FN, hFN0, hFN1, R, hR⟩ := hloops (Fin (n + 1) → ℝ) fN hloop
  obtain ⟨D, hD, hDout⟩ := FN.exists_support
  obtain ⟨FS, hFι, hFoff, hFC⟩ := Move.exists_implant hinj hι FN
  have hιD : IsClosed (ι '' D) := (hD.image hι.contMDiff.continuous).isClosed
  have hιDb : Disjoint (ι '' D) ((𝓡∂ 2).boundary S) := Set.disjoint_left.2 fun y hy hb => by
    have := image_subset_range ι D hy
    rw [hrange] at this
    exact this hb
  have hFS1 : ∀ x y, FS.toFun ((1, x), y) = y := fun x y => by
    by_cases hy : y ∈ range ι
    · obtain ⟨z, rfl⟩ := hy
      rw [hFι, hFN1]
      rfl
    · exact hFoff _ y hy
  have hFS0 : ∀ x y, FS.toFun ((0, x), y) = (k₀ x : S ≃ₜ S) y := fun x y => by
    by_cases hy : y ∈ range ι
    · obtain ⟨z, rfl⟩ := hy
      rw [hFι, hFN0, hfN]
    · rw [hFoff _ y hy, hKout x y fun hyK => hy (hKint hyK)]
  set Fd : ℝ × (Fin (n + 1) → ℝ) → nearFixing o := fun q =>
    ⟨_, mem_nearFixing_of_homotopy FS hιD hιDb (hFC D hDout) hFS1 q⟩ with hFd
  have hFdf : IsFamilyOver o Fd := by
    refine ⟨FS.contMDiff_toFun.comp (contMDiff_snd.prodMk contMDiff_fst), fun b hb v => ?_⟩
    filter_upwards [continuous_fst.continuousAt.eventually
      (hιD.isOpen_compl.mem_nhds fun h' => Set.disjoint_left.1 hιDb h' hb)] with w hw
    exact hFC D hDout w.2 w.1 hw
  have hFdi : IsFamilyOver o fun q => (Fd q)⁻¹ := by
    refine ⟨FS.contMDiff_invFun.comp (contMDiff_snd.prodMk contMDiff_fst), fun b hb v => ?_⟩
    filter_upwards [continuous_fst.continuousAt.eventually
      (hιD.isOpen_compl.mem_nhds fun h' => Set.disjoint_left.1 hιDb h' hb)] with w hw
    exact FS.invFun_eq_self (hFC D hDout) hw
  have hFd0 : ∀ x, Fd (0, x) = k₀ x := fun x => Subtype.ext (Homeomorph.ext (hFS0 x))
  have hFd1 : ∀ x, Fd (1, x) = 1 := fun x => Subtype.ext (Homeomorph.ext (hFS1 x))
  have hFdR : ∀ t x, R ≤ ‖x‖ → Fd (t, x) = 1 := fun t x hx =>
    Subtype.ext (Homeomorph.ext fun y => by
      show FS.toFun ((t, x), y) = y
      by_cases hy : y ∈ range ι
      · obtain ⟨z, rfl⟩ := hy
        rw [hFι, hR t x z hx]
      · exact hFoff _ y hy)
  exact ⟨R, Fd, hFdf, hFdi, hFd0, hFd1, hFdR⟩

/-- **What is left on one hyperplane extends.** A family in the class of the identity that is the
identity on the boundary hyperplanes is null-homotopic relative to them when loops of the interior
contract. -/
theorem exists_nullHomotopy {ι : N → S} (hinj : Injective ι)
    (hι : IsLocalDiffeomorph J (𝓡∂ 2) ∞ ι) (hrange : range ι = ((𝓡∂ 2).boundary S)ᶜ)
    (hloops : Move.LoopsContract J N) (h : diffeoFamilies o l)
    (hcl : ∀ s, classHom o (h.1 s) = 1)
    (hbd : ∀ (s : ExtSimplex l) k, s.1 k = 0 → h.1 s = 1) :
    ∃ H : ℝ × (Fin (l + 1) → ℝ) → nearFixing o, IsFamilyOver o H ∧
      (∀ s : ExtSimplex l, H (0, s.1) = h.1 s) ∧ (∀ t x, 1 / 2 ≤ t → H (t, x) = 1) ∧
      ∀ t (s : ExtSimplex l) k, s.1 k = 0 → H (t, s.1) = 1 := by
  classical
  obtain _ | n := l
  · -- one diffeomorphism isotopic to the identity
    obtain ⟨K, hKs, hKnear, hK0, hK1⟩ := exists_nearFixing_isotopy (o := o)
      (f := h.1 (ExtSimplex.vertex 0)) (k := (1 : nearFixing o))
      (Surface.Mod.mk_eq_mk_iff.1 ((hcl _).trans (map_one (classHom o)).symm))
    have hK : IsFamilyOver o K := ⟨hKs.comp (contMDiff_snd.prodMk contMDiff_fst), fun b hb t =>
      ((continuous_snd.prodMk continuous_fst : Continuous fun w : S × ℝ => (w.2, w.1)).continuousAt
        (x := (b, t))).eventually (hKnear b hb t)⟩
    refine ⟨fun q => K (Real.smoothTransition (2 * q.1)),
      hK.comp (σ := fun q : ℝ × (Fin 1 → ℝ) => Real.smoothTransition (2 * q.1))
        (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst)),
      fun s => ?_, fun t x ht => ?_, fun t s k hk => ?_⟩
    · show K (Real.smoothTransition (2 * 0)) = h.1 s
      rw [Real.smoothTransition.zero_of_nonpos (by norm_num), hK0,
        ExtSimplex.eq_vertex_zero s]
    · show K (Real.smoothTransition (2 * t)) = 1
      rw [Real.smoothTransition.one_of_one_le (by linarith), hK1]
    · obtain rfl : k = 0 := Fin.ext (by omega)
      have := s.2
      simp [hk] at this
  -- pushing off the boundary hyperplanes
  obtain ⟨δ, hδpos, push, hpushs, hpushsum, hpush0, hpush1, hpushzero⟩ := exists_push n
  set pushPt : ℝ → (Fin (n + 2) → ℝ) → ExtSimplex (n + 1) :=
    fun t x => ⟨push t x, hpushsum t x⟩ with hpushPt
  -- the loop
  set chart : (Fin (n + 1) → ℝ) → (Fin (n + 2) → ℝ) := fun x => Fin.cons (1 - ∑ i, x i) x
    with hchart
  have hchartsum : ∀ x, ∑ k, chart x k = 1 := fun x => by
    simp [hchart, Fin.sum_univ_succ]
  have hcharts : ContDiff ℝ ∞ chart := contDiff_pi.2 fun k => by
    refine Fin.cases ?_ (fun i => ?_) k
    · simpa [hchart] using contDiff_const.sub (ContDiff.sum fun i _ => contDiff_apply ℝ ℝ i)
    · simpa [hchart] using contDiff_apply ℝ ℝ i
  have hh := isDiffeoFamily_iff.1 h.2
  have hhinv := isDiffeoFamily_iff.1 h.2.inv
  set k₀ : (Fin (n + 1) → ℝ) → nearFixing o := fun x => h.1 (pushPt 1 (chart x)) with hk₀
  have hσk : ContDiff ℝ ∞ fun x => push 1 (chart x) :=
    hpushs.comp (contDiff_const.prodMk hcharts)
  have hsp : ∀ x, simplexPoint (push 1 (chart x)) = pushPt 1 (chart x) := fun x =>
    simplexPoint_val (pushPt 1 (chart x))
  have hk₀f : IsFamilyOver o k₀ := by
    simpa [Function.comp_def, hsp] using hh.comp hσk
  have hk₀i : IsFamilyOver o fun x => (k₀ x)⁻¹ := by
    simpa [Function.comp_def, hsp] using hhinv.comp hσk
  set C : Set (Fin (n + 1) → ℝ) := {x | ∀ k, δ ≤ chart x k} with hC
  have hCk : ∀ x ∉ C, k₀ x = 1 := fun x hx => by
    simp only [hC, mem_ofPred_eq, not_forall, not_le] at hx
    obtain ⟨k, hk⟩ := hx
    exact hbd _ k (hpushzero 1 ⟨chart x, hchartsum x⟩ k (.inr ⟨le_rfl, hk.le⟩))
  have hCc : IsCompact C := by
    refine (isCompact_Icc (a := fun _ : Fin (n + 1) => (0 : ℝ))
        (b := fun _ => 1)).of_isClosed_subset
      (by simpa [hC, ofPred_forall] using isClosed_iInter fun k =>
        isClosed_le continuous_const ((continuous_apply k).comp hcharts.continuous))
      fun x hx => ?_
    have hnn : ∀ k, 0 ≤ chart x k := fun k => le_trans (by positivity) (hx k)
    refine ⟨fun i => by simpa [hchart] using hnn i.succ, fun i => ?_⟩
    have := Finset.single_le_sum (f := chart x) (fun k _ => hnn k) (Finset.mem_univ i.succ)
    rw [hchartsum] at this
    simpa [hchart] using this
  obtain ⟨R, Fd, hFdf, hFdi, hFd0, hFd1, hFdR⟩ :=
    exists_contraction hinj hι hrange hloops hk₀f hk₀i hCc hCk
  set L : ℝ := ((n + 2 : ℕ) : ℝ) with hL
  have hLpos : 0 < L := by positivity
  set T : ℝ → ℝ := Real.smoothTransition with hT
  have hTI : ∀ t, T t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  -- the homotopy
  set M : ℝ := L * (max R 0) + 1 with hM
  have hMpos : 0 < M := by positivity
  set μ : ℝ → ℝ := fun t => 1 + T (8 * t - 1) * (L * M) with hμ
  set tail : (Fin (n + 2) → ℝ) → (Fin (n + 1) → ℝ) := fun x i => x i.succ with htail
  set scaled : ℝ × (Fin (n + 2) → ℝ) → (Fin (n + 2) → ℝ) :=
    fun q k => 1 / L + μ q.1 * ((simplexPoint q.2).1 k - 1 / L) with hscaled
  have hscaledsum : ∀ q, ∑ k, scaled q k = 1 := fun q => by
    simp only [hscaled, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      (simplexPoint q.2).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← hL]
    field_simp
    ring
  have hTs : ∀ a b : ℝ, ContDiff ℝ ∞ fun q : ℝ × (Fin (n + 2) → ℝ) => T (a * q.1 - b) :=
    fun a b => Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_fst).sub contDiff_const)
  have hscaleds : ContDiff ℝ ∞ scaled := contDiff_pi.2 fun k => contDiff_const.add
    ((contDiff_const.add ((hTs 8 1).mul contDiff_const)).mul
      (((contDiff_apply ℝ ℝ k).comp (contDiff_simplexPoint.comp contDiff_snd)).sub contDiff_const))
  set X : ℝ × (Fin (n + 2) → ℝ) → (Fin (n + 1) → ℝ) := fun q => tail (scaled q) with hX
  have hXs : ContDiff ℝ ∞ X := contDiff_pi.2 fun i => (contDiff_apply ℝ ℝ i.succ).comp hscaleds
  have hchartX : ∀ q, chart (X q) = scaled q := fun q => by
    have := hscaledsum q
    rw [Fin.sum_univ_succ] at this
    funext k
    refine Fin.cases ?_ (fun i => ?_) k <;> simp [hchart, hX, htail]
    linarith
  set H : ℝ × (Fin (n + 2) → ℝ) → nearFixing o := fun q =>
    Fd (T (8 * q.1 - 2), X q) * (Fd (0, X q))⁻¹ * h.1 (pushPt (8 * q.1) (scaled q)) with hH
  have hμ1 : ∀ t, T (8 * t - 1) = 1 → μ t = 1 + L * M := fun t ht => by simp [hμ, ht]
  refine ⟨H, ?_, fun s => ?_, fun t x ht => ?_, fun t s k hk => ?_⟩
  · have hA : IsFamilyOver o (Fd ∘ fun q => (T (8 * q.1 - 2), X q)) :=
      hFdf.comp ((hTs 8 2).prodMk hXs)
    have hB : IsFamilyOver o ((fun q => (Fd q)⁻¹) ∘ fun q => ((0 : ℝ), X q)) :=
      hFdi.comp (contDiff_const.prodMk hXs)
    have hHe : H = (Fd ∘ fun q => (T (8 * q.1 - 2), X q)) *
        ((fun q => (Fd q)⁻¹) ∘ fun q => ((0 : ℝ), X q)) *
          fun q => h.1 (pushPt (8 * q.1) (scaled q)) := by
      funext q
      simp only [hH, Pi.mul_apply, Function.comp_apply]
    rw [hHe]
    refine (hA.mul hB).mul ?_
    have hσ : ContDiff ℝ ∞ fun q : ℝ × (Fin (n + 2) → ℝ) => push (8 * q.1) (scaled q) :=
      hpushs.comp ((contDiff_const.mul contDiff_fst).prodMk hscaleds)
    have e : ∀ q : ℝ × (Fin (n + 2) → ℝ), simplexPoint (push (8 * q.1) (scaled q)) =
        pushPt (8 * q.1) (scaled q) := fun q => simplexPoint_val (pushPt _ _)
    have hC := hh.comp hσ
    simp only [Function.comp_def, e] at hC
    exact hC
  · have hc : T (8 * (0 : ℝ) - 2) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have hs : scaled (0, s.1) = s.1 := by
      funext k
      simp [hscaled, hμ, hT, Real.smoothTransition.zero_of_nonpos, simplexPoint_val]
    show Fd (T (8 * 0 - 2), X (0, s.1)) * (Fd (0, X (0, s.1)))⁻¹ * h.1 (pushPt _ _) = h.1 s
    rw [hc, mul_inv_cancel, one_mul, hs]
    exact congrArg h.1 (Subtype.ext (hpush0 s _ (by norm_num)))
  · show Fd (T (8 * t - 2), X (t, x)) * (Fd (0, X (t, x)))⁻¹ * h.1 (pushPt _ _) = 1
    rw [hT, Real.smoothTransition.one_of_one_le (by linarith), hFd1, one_mul, hFd0, hk₀]
    simp only [hchartX]
    have e : pushPt (8 * t) (scaled (t, x)) = pushPt 1 (scaled (t, x)) := by
      simp [hpushPt, hpush1 (8 * t) (by linarith)]
    rw [e, inv_mul_cancel]
  · show Fd (T (8 * t - 2), X (t, s.1)) * (Fd (0, X (t, s.1)))⁻¹ * h.1 (pushPt _ _) = 1
    have hμge : 1 ≤ μ t := by
      have := (hTI (8 * t - 1)).1
      simp only [hμ]
      nlinarith [mul_pos hLpos hMpos]
    have hsk : scaled (t, s.1) k = (1 - μ t) / L := by
      simp [hscaled, simplexPoint_val, hk]
      ring
    have h3 : h.1 (pushPt (8 * t) (scaled (t, s.1))) = 1 := by
      refine hbd _ k (hpushzero (8 * t) ⟨scaled (t, s.1), hscaledsum _⟩ k ?_)
      rcases le_or_gt t (1 / 8) with ht | ht
      · left
        simp [hsk, hμ, hT, Real.smoothTransition.zero_of_nonpos (show 8 * t - 1 ≤ 0 by linarith)]
      · right
        refine ⟨by linarith, ?_⟩
        show scaled (t, s.1) k ≤ δ
        rw [hsk]
        exact le_trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hLpos.le) (by positivity)
    rw [h3, mul_one]
    rcases le_or_gt (8 * t - 2) 0 with ht | ht
    · rw [hT, Real.smoothTransition.zero_of_nonpos ht, mul_inv_cancel]
    · have hm := hμ1 t (Real.smoothTransition.one_of_one_le (by linarith))
      have hfar : R ≤ ‖X (t, s.1)‖ := by
        have hneg : scaled (t, s.1) k = -M := by
          rw [hsk, hm]; field_simp; ring
        have hR0 : R ≤ max R 0 := le_max_left _ _
        by_contra hlt
        push Not at hlt
        have hb : ∀ i, |scaled (t, s.1) (Fin.succ i)| ≤ max R 0 := fun i =>
          ((norm_le_pi_norm (X (t, s.1)) i).trans hlt.le).trans hR0
        have hLge : (n + 1 : ℝ) + 1 ≤ L := by simp [hL]; linarith
        have hm0 : 0 ≤ max R 0 := le_max_right _ _
        revert hneg
        refine Fin.cases ?_ (fun i => ?_) k <;> intro hneg
        · have hs := hscaledsum (t, s.1)
          rw [Fin.sum_univ_succ, hneg] at hs
          have : ∑ i : Fin (n + 1), scaled (t, s.1) i.succ ≤ ∑ _i : Fin (n + 1), max R 0 :=
            Finset.sum_le_sum fun i _ => (abs_le.1 (hb i)).2
          simp at this
          nlinarith
        · have := (abs_le.1 (hb i)).1
          rw [hneg] at this
          nlinarith
      rw [hFdR _ _ hfar, hFdR _ _ hfar]
      simp

/-- **Contracting loops of the interior fills families of diffeomorphisms.** -/
theorem fillsDiffeoFamilies_of_loopsContract {ι : N → S} (hinj : Injective ι)
    (hι : IsLocalDiffeomorph J (𝓡∂ 2) ∞ ι) (hrange : range ι = ((𝓡∂ 2).boundary S)ᶜ)
    (hloops : Move.LoopsContract J N) : FillsDiffeoFamilies o := by
  classical
  intro l g hg
  obtain ⟨v, u, huv⟩ : ∃ v u : Fin (l + 2), u ≠ v := ⟨0, 1, by simp⟩
  obtain ⟨G, hG⟩ := exists_eq_on_faces_mul (g := g) v (Finset.notMem_erase v Finset.univ)
    fun i _ => ⟨pullbackFamily (Function.invFun i.succAbove) ⟨_, (hg i).1⟩, fun s hs => by
      show g (ExtSimplex.map i.succAbove (ExtSimplex.map (Function.invFun i.succAbove) s)) = g s
      exact congrArg g (ExtSimplex.map_faceProj i s hs)⟩
  have hG' : ∀ i ≠ v, ∀ s : ExtSimplex (l + 1), s.1 i = 0 → G.1 s = g s := fun i hi =>
    hG i (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)
  have hGcl : ∀ s, classHom o (G.1 s) = 1 := fun s => by
    have hu := ExtSimplex.map_succAbove_val_self u (ExtSimplex.vertex 0 : ExtSimplex l)
    rw [classHom_eq G s (ExtSimplex.map u.succAbove (ExtSimplex.vertex 0)), hG' u huv _ hu]
    exact (hg u).2 _
  -- what is left on the last hyperplane
  set h : diffeoFamilies o l := (pullbackFamily v.succAbove G)⁻¹ * ⟨_, (hg v).1⟩ with hh
  have hval : ∀ s, h.1 s = (G.1 (ExtSimplex.map v.succAbove s))⁻¹ *
      g (ExtSimplex.map v.succAbove s) := fun s => rfl
  obtain ⟨H, hH, h0, h1, hHbd⟩ := exists_nullHomotopy hinj hι hrange hloops h
    (fun s => by rw [hval, map_mul, map_inv, hGcl, (hg v).2, inv_one, one_mul])
    (fun s k hk => by
      rw [hval, hG' _ (Fin.succAbove_ne v k) _ (by rw [ExtSimplex.map_succAbove_val_succAbove, hk]),
        inv_mul_cancel])
  obtain ⟨F, hF1, hFv⟩ := exists_cone v h hH h0 h1 hHbd
  refine ⟨G * F, fun s => ?_, fun j s hs => ?_⟩
  · show classHom o (G.1 s * F.1 s) = 1
    rw [map_mul, hGcl, one_mul, classHom_eq F s (ExtSimplex.map u.succAbove (ExtSimplex.vertex 0)),
      hF1 u huv _ (ExtSimplex.map_succAbove_val_self _ _), map_one]
  · show G.1 s * F.1 s = g s
    by_cases hj : j = v
    · subst hj
      obtain ⟨z, rfl⟩ : ∃ z, ExtSimplex.map j.succAbove z = s :=
        ⟨_, ExtSimplex.map_faceProj j s hs⟩
      rw [hFv z, hval, mul_inv_cancel_left]
    · rw [hG' j hj s hs, hF1 j hj s hs, mul_one]

end StableMappingClass.Classifying
