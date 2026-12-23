/-
Moves of the heights of webs and unions of webs at separated heights.
-/
import Canon.Skein.SLn.Web
import Canon.Lemmas.Skein.SLnCut.Diffeotopy
import Canon.Lemmas.Skein.SLnWeb.LooseUnion
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Moving and uniting webs

An increasing change of the height carries a web to a web, and to an isotopic one.  Two webs
without common points and with different heights of end points on each wall, for instance at
heights of opposite signs, together form a web.

## Main results

* `Skein.FramedWeb.exists_isotopic_liftHeight`: the web moved into the range of a height change.
* `Skein.IsWebParam.append_of_disjoint`, `Skein.IsWebParam.append`: the union of two separated
  webs.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE nC' nE' : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {c' : Fin nC' → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e' : Fin nE' → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- A framed curve of the thickened surface with the heights changed by `g`. -/
def liftHeight (g : ℝ → ℝ) (F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  fun t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map id g) (F t)

omit [IsManifold I ∞ S] in
/-- A change of the height scales the vertical part of a vector and keeps the horizontal one. -/
theorem mfderiv_changeHeight {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x : S × ℝ) (v : E) (r : ℝ) :
    mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map id g) x (v, r) =
      (v, r * deriv g x.2) := by
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g x.2 (fderiv ℝ g x.2) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hg.differentiable (by simp)).differentiableAt.hasFDerivAt)
  rw [(HasMFDerivAt.prodMap (hasMFDerivAt_id x.1) hd).mfderiv]
  rw [hd.mfderiv]
  refine Prod.ext ?_ ?_
  · show mfderiv I I id x.1 v = v
    rw [mfderiv_id]
    rfl
  · show fderiv ℝ g x.2 r = r * deriv g x.2
    rw [fderiv_eq_smul_deriv, smul_eq_mul]

/-- A change of the height with positive derivative carries a web to a web. -/
theorem IsWebParam.liftHeight {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hpos : ∀ x, 0 < deriv g x)
    (h : IsWebParam n c e) :
    IsWebParam n (fun i => liftHeight g (c i)) (fun j => liftHeight g (e j)) := by
  obtain ⟨hc, he, hcc, hce, hee, hbd, hht, hv⟩ := h
  have hgi : Function.Injective g := (strictMono_of_deriv_pos hpos).injective
  have hΦ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (Prod.map (id : S → S) g) :=
    contMDiff_id.prodMap hg.contMDiff
  have hΦd : MDifferentiable (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map (id : S → S) g) :=
    hΦ.mdifferentiable (by simp)
  have hΦi : Function.Injective (Prod.map (id : S → S) g) := Function.injective_id.prodMap hgi
  have hinj : ∀ x : S × ℝ, Function.Injective
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map (id : S → S) g) x) := by
    rintro x ⟨v, r⟩ ⟨v', r'⟩ heq
    rw [mfderiv_changeHeight hg, mfderiv_changeHeight hg] at heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    exact Prod.ext h1 (mul_right_cancel₀ (hpos _).ne' h2)
  have hcurve : ∀ (F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Set ℝ),
      UniqueMDiffOn 𝓘(ℝ, ℝ) s → IsFramedCurve F s → IsFramedCurve (Skein.liftHeight g F) s := by
    intro F s hs hF
    refine ⟨hΦ.comp_contMDiffOn hF.1,
      (hΦ.continuous_tangentMap (by simp)).comp_continuousOn hF.2.1, fun t ht => ?_⟩
    show LinearIndependent ℝ ![curveVelocity
      (fun t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map id g) (F t)) s t, _]
    rw [curveVelocity_tangentMap (hΦd _) ((hF.1 t ht).mdifferentiableWithinAt (by simp)) (hs t ht)]
    refine LinearIndependent.pair_iff.2 fun a b hab =>
      LinearIndependent.pair_iff.1 (hF.2.2 t ht) a b ?_
    refine hinj (F t).proj ?_
    rw [map_zero, map_add, map_smul, map_smul]
    exact hab
  have hI : UniqueMDiffOn 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) :=
    uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Icc zero_lt_one)
  have hend : ∀ x, endTime x ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  have hvel : ∀ x, endVelocity (fun j => Skein.liftHeight g (e j)) x =
      mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map id g) (endFrame e x).proj
        (endVelocity e x) := fun x => curveVelocity_tangentMap (hΦd _)
      (((he x.1).1.1 _ (hend x.2)).mdifferentiableWithinAt (by simp)) (hI _ (hend x.2))
  refine ⟨fun i => ⟨hcurve _ _ uniqueMDiffOn_univ (hc i).1,
      fun t => by simp only [Skein.liftHeight, (hc i).2.1 t], (hc i).2.2⟩,
    fun j => ⟨hcurve _ _ hI (he j).1, (he j).2⟩,
    fun i i' t t' h => hcc i i' t t' (hΦi h),
    fun i j t t' ht' h => hce i j t t' ht' (hΦi h),
    fun j j' t ht t' ht' h => hee j j' t ht t' ht' (hΦi h),
    fun x hx => ?_, fun x y hx hy h1 h2 => hht x y hx hy h1 (hgi h2), fun x hx => ?_⟩
  · obtain ⟨r, hr, heq⟩ := hbd x hx
    refine ⟨r * deriv g (endFrame e x).proj.2, mul_pos hr (hpos _), ?_⟩
    show mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map id g) (endFrame e x).proj
      (endFraming e x) = _
    rw [heq]
    exact mfderiv_changeHeight hg _ _ _
  · obtain ⟨hcard, hall⟩ := hv x hx
    have hiff : ∀ y, (endFrame (fun j => Skein.liftHeight g (e j)) y).proj =
        (endFrame (fun j => Skein.liftHeight g (e j)) x).proj ↔
        (endFrame e y).proj = (endFrame e x).proj := fun y =>
      ⟨fun h => hΦi h, fun h => congrArg (Prod.map id g) h⟩
    refine ⟨by simp only [hiff, hcard], fun y hy => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hall y ((hiff y).1 hy)
    refine ⟨h1, congrArg (tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map id g)) h2,
      h3.imp_right fun h3 a r ha heq => h3 a r ha ?_⟩
    rw [hvel, hvel, (hiff y).1 hy] at heq
    refine hinj (endFrame e x).proj ?_
    rw [heq]
    exact ((map_add _ _ _).trans (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))).symm

/-- A change of the height with positive derivative carries a web to an isotopic web. -/
theorem FramedWeb.exists_isotopic_liftHeight (W : FramedWeb I S n) {G : ℝ → ℝ}
    (hG : ContDiff ℝ ∞ G) (hpos : ∀ x, 0 < deriv G x) :
    ∃ U : FramedWeb I S n, W.Isotopic U ∧
      ∃ (kC kE : ℕ) (cU : Fin kC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
        (eU : Fin kE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (s : Fin kE → Bool → Fin n),
        IsWebParam n cU eU ∧ U.frames = webFrames cU eU ∧ U.vertices = webVertices eU ∧
        U.states = webStates eU s ∧ (∀ i t, (cU i t).proj.2 ∈ range G) ∧
        (∀ j t, (eU j t).proj.2 ∈ range G) ∧
        (W.IsClosed → U.IsClosed) := by
  obtain ⟨kC, kE, c₀, e₀, s, h, hf, hvx, hs⟩ := W.exists_param
  set g : ℝ → ℝ → ℝ := fun u x => (1 - u) * x + u * G x with hgdef
  have hgd : ∀ u, ContDiff ℝ ∞ (g u) := fun u =>
    ((contDiff_const.mul contDiff_id).add (contDiff_const.mul hG))
  have hgp : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, 0 < deriv (g u) x := by
    intro u hu x
    have hd : HasDerivAt (g u) ((1 - u) * 1 + u * deriv G x) x :=
      ((hasDerivAt_id x).const_mul (1 - u)).fun_add
        ((hG.differentiable (by simp) x).hasDerivAt.const_mul u)
    rw [hd.deriv]
    rcases eq_or_lt_of_le hu.1 with rfl | hlt
    · norm_num
    · nlinarith [mul_pos hlt (hpos x), hu.2]
  have hg1 : g 1 = G := funext fun x => by simp [hgdef]
  have hg0 : g 0 = id := funext fun x => by simp [hgdef]
  have hw := h.liftHeight hG hpos
  have hid : ∀ F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ), Skein.liftHeight (g 0) F = F :=
    fun F => funext fun t => by
      rw [hg0]
      exact congrFun (tangentMap_id (I := I.prod 𝓘(ℝ, ℝ)) (M := S × ℝ)) (F t)
  have hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × S × ℝ => Prod.map (id : S → S) (g q.1) q.2 := by
    refine (contMDiff_fst.comp contMDiff_snd).prodMk ?_
    have hg2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => g p.1 p.2 :=
      ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
        (contDiff_fst.mul (hG.comp contDiff_snd))
    exact hg2.contMDiff.comp
      (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd))
  refine ⟨⟨_, _, _, kC, kE, _, _, s, hw, rfl, rfl, rfl⟩, .rel _ _
    ⟨kC, kE, fun u i => Skein.liftHeight (g u) (c₀ i), fun u j => Skein.liftHeight (g u) (e₀ j), s,
      fun i => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩,
      fun u hu => h.liftHeight (hgd u) (hgp u hu), ?_, ?_, ?_,
      by simp only [hg1], by simp only [hg1], by simp only [hg1]⟩,
    kC, kE, _, _, s, hw, rfl, rfl, rfl, fun i t => ⟨_, rfl⟩, fun j t => ⟨_, rfl⟩, fun hW k => ?_⟩
  · refine hΨ.comp (f := fun p : ℝ × ℝ => (p.1, (c₀ i p.2).proj)) ?_
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiff_fst.prodMk ((contMDiffOn_univ.1 (h.1 i).1.1).comp contMDiff_snd)
  · exact (continuous_tangentMap_family (Ψ := fun u => Prod.map id (g u)) hΨ).comp
      (continuous_fst.prodMk ((continuousOn_univ.1 (h.1 i).1.2.1).comp continuous_snd))
  · refine hΨ.comp_contMDiffOn (f := fun p : ℝ × ℝ => (p.1, (e₀ j p.2).proj)) ?_
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiffOn_fst.prodMk ((h.2.1 j).1.1.comp contMDiffOn_snd fun q hq => hq.2)
  · exact (continuous_tangentMap_family (Ψ := fun u => Prod.map id (g u)) hΨ).comp_continuousOn
      (continuousOn_fst.prodMk ((h.2.1 j).1.2.1.comp continuousOn_snd fun q hq => hq.2))
  · simpa only [hid] using hf
  · simpa only [hid] using hvx
  · simpa only [hid] using hs
  refine eq_empty_iff_forall_notMem.2 fun p ⟨hb, x, hx, hk⟩ => ?_
  refine (eq_empty_iff_forall_notMem.1 (hW k)) (endFrame e₀ x).proj ?_
  rw [hs]
  exact ⟨by rw [← hx] at hb; exact hb, x, rfl, hk⟩

/-- A union over appended families is the union of the two unions. -/
theorem iUnion_append {α β : Type*} {a b : ℕ} (f : α → Set β) (u : Fin a → α) (v : Fin b → α) :
    ⋃ i, f (Fin.append u v i) = (⋃ i, f (u i)) ∪ ⋃ i, f (v i) := by
  refine subset_antisymm (iUnion_subset fun i => ?_) (union_subset ?_ ?_)
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact subset_union_of_subset_left (subset_iUnion (fun i => f (u i)) i) _
    · rw [Fin.append_right]
      exact subset_union_of_subset_right (subset_iUnion (fun i => f (v i)) i) _
  · exact iUnion_subset fun i =>
      Fin.append_left u v i ▸ subset_iUnion (fun i => f (Fin.append u v i)) _
  · exact iUnion_subset fun i =>
      Fin.append_right u v i ▸ subset_iUnion (fun i => f (Fin.append u v i)) _

omit [IsManifold I ∞ S] in
/-- The ends of appended edges are those of the two families. -/
theorem exists_endFrame_append {p : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) → Prop} :
    (∃ x, p (endFrame (Fin.append e e') x)) ↔
      (∃ x, p (endFrame e x)) ∨ ∃ x, p (endFrame e' x) := by
  constructor
  · rintro ⟨⟨j, b⟩, hj⟩
    revert hj
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · intro hj
      exact .inl ⟨(i, b), by simpa [endFrame] using hj⟩
    · intro hj
      exact .inr ⟨(i, b), by simpa [endFrame] using hj⟩
  · rintro (⟨⟨i, b⟩, h⟩ | ⟨⟨i, b⟩, h⟩)
    · exact ⟨(Fin.castAdd _ i, b), by simpa [endFrame] using h⟩
    · exact ⟨(Fin.natAdd _ i, b), by simpa [endFrame] using h⟩

omit [IsManifold I ∞ S] in
/-- The oriented framed points of appended families. -/
theorem webFrames_append :
    webFrames (Fin.append c c') (Fin.append e e') = webFrames c e ∪ webFrames c' e' := by
  simp only [webFrames, iUnion_append (fun F => framedPoints F univ),
    iUnion_append (fun F => framedPoints F (Icc 0 1))]
  ac_rfl

omit [IsManifold I ∞ S] in
/-- The vertices of appended edges. -/
theorem webVertices_append :
    webVertices (Fin.append e e') = webVertices e ∪ webVertices e' := by
  ext q
  simp only [webVertices, mem_ofPred_eq, mem_union]
  rw [exists_endFrame_append (p := fun z => z.proj = q)]
  tauto

omit [IsManifold I ∞ S] in
/-- The end points with a given state of appended edges. -/
theorem webStates_append (s : Fin nE → Bool → Fin n) (s' : Fin nE' → Bool → Fin n) (k : Fin n) :
    webStates (Fin.append e e') (Fin.append s s') k = webStates e s k ∪ webStates e' s' k := by
  ext q
  simp only [webStates, mem_ofPred_eq, mem_union]
  constructor
  · rintro ⟨hq, ⟨j, b⟩, hj⟩
    revert hj
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · intro hj
      exact .inl ⟨hq, (i, b), by simpa [endFrame] using hj⟩
    · intro hj
      exact .inr ⟨hq, (i, b), by simpa [endFrame] using hj⟩
  · rintro (⟨hq, ⟨i, b⟩, hi⟩ | ⟨hq, ⟨i, b⟩, hi⟩)
    · exact ⟨hq, (Fin.castAdd _ i, b), by simpa [endFrame] using hi⟩
    · exact ⟨hq, (Fin.natAdd _ i, b), by simpa [endFrame] using hi⟩

/-- Two webs without common points, with different heights at their end points on one wall,
together form a web. -/
theorem IsWebParam.append_of_disjoint (h : IsWebParam n c e) (h' : IsWebParam n c' e')
    (hdis : Disjoint (Sigma.fst '' webFrames c e) (Sigma.fst '' webFrames c' e'))
    (hwall : ∀ x y, (endFrame e x).proj.1 ∈ I.boundary S →
      (endFrame e' y).proj.1 ∈ I.boundary S →
      connectedComponentIn (I.boundary S) (endFrame e x).proj.1 =
        connectedComponentIn (I.boundary S) (endFrame e' y).proj.1 →
      (endFrame e x).proj.2 ≠ (endFrame e' y).proj.2) :
    IsWebParam n (Fin.append c c') (Fin.append e e') := by
  obtain ⟨hl, hd⟩ := isWebParam_iff_isLooseWebParam.1 h
  obtain ⟨hl', hd'⟩ := isWebParam_iff_isLooseWebParam.1 h'
  refine isWebParam_iff_isLooseWebParam.2 ⟨hl.append_of_disjoint hl' hdis hwall, ?_⟩
  have sep : ∀ x y, (endFrame e x).proj ≠ (endFrame e' y).proj := fun x y hxy =>
    disjoint_left.1 hdis (endFrame_proj_mem c e x) (hxy ▸ endFrame_proj_mem c' e' y)
  have hlf : ∀ i b, endFraming (Fin.append e e') (Fin.castAdd nE' i, b) = endFraming e (i, b) :=
    fun i b => congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ))
      (endFrame_append_left i b)
  have hrf : ∀ i b, endFraming (Fin.append e e') (Fin.natAdd nE i, b) = endFraming e' (i, b) :=
    fun i b => congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ))
      (endFrame_append_right i b)
  have hlv : ∀ i b, endVelocity (Fin.append e e') (Fin.castAdd nE' i, b) = endVelocity e (i, b) :=
    fun i b => congrArg (fun F => (curveVelocity F (Icc 0 1) (endTime b) : E × ℝ))
      (Fin.append_left e e' i)
  have hrv : ∀ i b, endVelocity (Fin.append e e') (Fin.natAdd nE i, b) = endVelocity e' (i, b) :=
    fun i b => congrArg (fun F => (curveVelocity F (Icc 0 1) (endTime b) : E × ℝ))
      (Fin.append_right e e' i)
  rintro ⟨j, b⟩ hx ⟨j', b'⟩ hy hne
  revert hx hy hne
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j' <;>
    simp only [endFrame_append_left, endFrame_append_right, hlf, hrf, hlv, hrv] <;>
    intro hx hy hne
  · exact hd (j, b) hx (j', b') hy fun he => hne (by rw [(Prod.mk.inj he).1, (Prod.mk.inj he).2])
  · exact absurd hy.symm (sep _ _)
  · exact absurd hy (sep _ _)
  · exact hd' (j, b) hx (j', b') hy fun he => hne (by rw [(Prod.mk.inj he).1, (Prod.mk.inj he).2])

/-- Two webs at heights of opposite signs together form a web. -/
theorem IsWebParam.append (h : IsWebParam n c e) (h' : IsWebParam n c' e')
    (hpc : ∀ i t, 0 < (c i t).proj.2) (hpe : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, 0 < (e j t).proj.2)
    (hnc : ∀ i t, (c' i t).proj.2 < 0) (hne : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e' j t).proj.2 < 0) :
    IsWebParam n (Fin.append c c') (Fin.append e e') := by
  have hE : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  refine h.append_of_disjoint h' (disjoint_left.2 ?_) fun x y _ _ _ =>
    ((hne y.1 _ (hE y.2)).trans (hpe x.1 _ (hE x.2))).ne'
  rintro _ ⟨_, hp, rfl⟩ ⟨_, hq, hpq⟩
  rcases hp with hp | hp <;> obtain ⟨i, t, ht, _, _, _, _, _, rfl⟩ := mem_iUnion.1 hp <;>
    rcases hq with hq | hq <;> obtain ⟨k, s, hs, _, _, _, _, _, rfl⟩ := mem_iUnion.1 hq
  · exact lt_asymm (hpc i t) ((congrArg Prod.snd hpq).symm.trans_lt (hnc k s))
  · exact lt_asymm (hpc i t) ((congrArg Prod.snd hpq).symm.trans_lt (hne k s hs))
  · exact lt_asymm (hpe i t ht) ((congrArg Prod.snd hpq).symm.trans_lt (hnc k s))
  · exact lt_asymm (hpe i t ht) ((congrArg Prod.snd hpq).symm.trans_lt (hne k s hs))

namespace FramedWeb

/-- A web at positive and one at negative heights have a union. -/
theorem exists_union {U₁ U₂ : FramedWeb I S n} (h₁ : ∀ z ∈ U₁.carrier, 0 < z.2)
    (h₂ : ∀ z ∈ U₂.carrier, z.2 < 0) :
    ∃ W : FramedWeb I S n, W.frames = U₁.frames ∪ U₂.frames ∧
      W.vertices = U₁.vertices ∪ U₂.vertices ∧ ∀ k, W.states k = U₁.states k ∪ U₂.states k := by
  obtain ⟨nC, nE, c, e, s, hw, hf, hv, hs⟩ := U₁.exists_param
  obtain ⟨nC', nE', c', e', s', hw', hf', hv', hs'⟩ := U₂.exists_param
  rw [carrier, hf] at h₁
  rw [carrier, hf'] at h₂
  exact ⟨⟨_, _, _, _, _, _, _, Fin.append s s',
    hw.append hw' (fun i t => h₁ _ (circle_proj_mem c e i t))
      (fun j t ht => h₁ _ (edge_proj_mem c e j ht)) (fun i t => h₂ _ (circle_proj_mem c' e' i t))
      fun j t ht => h₂ _ (edge_proj_mem c' e' j ht), rfl, rfl, rfl⟩,
    by simp [webFrames_append, hf, hf'], by simp [webVertices_append, hv, hv'],
    fun k => by simp [webStates_append, hs, hs']⟩

end FramedWeb

end Skein

end
