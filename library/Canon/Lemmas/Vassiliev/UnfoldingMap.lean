/-
Singular links and their unfoldings under maps, changes of the parameters of an unfolding, and
isotopies between the members of an unfolding.
-/
import Canon.Lemmas.Knot.SingularLinkMap

/-!
# Unfoldings of singular links: images, changes of parameter, isotopies

Tools for moving a singular link together with an unfolding of it
(`Knot.MarkedSingularLink.IsUnfolding`) from one manifold to another, and for comparing the members
of an unfolding.

## Main results

* `Knot.MarkedSingularLink.mapOn`, `Knot.MarkedSingularLink.IsUnfolding.mapOn`: the image of a
  singular link, and of an unfolding of it, under a map that is smooth, injective and of injective
  differential on an open set containing all the members of the unfolding.  For a map with these
  properties on the whole manifold this is `Knot.MarkedSingularLink.map`
  (`Knot.MarkedSingularLink.mapOn_univ`).
* `Knot.MarkedSingularLink.IsUnfolding.comp_coord`: an unfolding stays one when every coordinate of
  its parameter is run through a smooth function that vanishes only at `0`, with nonzero derivative
  there.
* `Knot.MarkedSingularLink.IsUnfolding.isotopic_link`: two members of an unfolding whose parameters
  lie in the same open orthant of `ℝ ^ k` are isotopic links.
* `Knot.MarkedSingularLink.IsUnfolding.exists_forall_abs_le_ne`: the members of an unfolding with
  small parameters miss a given point off the singular link.
-/

open scoped Manifold ContDiff

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {n k : ℕ}

/-! ### Velocities of image curves and of reparametrised curves -/

/-- The velocity of a curve run through by a change of parameter `φ` is the velocity of the curve
multiplied by the derivative of `φ`. -/
theorem velocity_comp_of_hasDerivAt {γ : ℝ → M} {φ : ℝ → ℝ} {t c : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (φ t)) (hφ : HasDerivAt φ c t) :
    velocity I (fun s => γ (φ s)) t = c • (velocity I γ (φ t) : E) := by
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ t := hφ.differentiableAt.mdifferentiableAt
  have h3 : mfderiv 𝓘(ℝ, ℝ) I (γ ∘ φ) t =
      (mfderiv 𝓘(ℝ, ℝ) I γ (φ t)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ t) := mfderiv_comp t hγ h2
  have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ t (1 : ℝ) = c := by
    have e : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ t = fderiv ℝ φ t := mfderiv_eq_fderiv
    have e' : fderiv ℝ φ t (1 : ℝ) = c := fderiv_apply_one_eq_deriv.trans hφ.deriv
    rw [e]
    exact e'
  have h5 : mfderiv 𝓘(ℝ, ℝ) I γ (φ t) (c • (1 : ℝ)) = c • mfderiv 𝓘(ℝ, ℝ) I γ (φ t) (1 : ℝ) :=
    (mfderiv 𝓘(ℝ, ℝ) I γ (φ t)).map_smul c (1 : ℝ)
  rw [smul_eq_mul, mul_one] at h5
  show mfderiv 𝓘(ℝ, ℝ) I (γ ∘ φ) t (1 : ℝ) = _
  rw [h3]
  show mfderiv 𝓘(ℝ, ℝ) I γ (φ t) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ t (1 : ℝ)) = _
  rw [h4]
  exact h5

/-- The differential of the image of a curve under a map does not vanish where the differential of
the curve does not vanish and the differential of the map is injective. -/
theorem mfderiv_comp_ne_zero_of_injective {g : M → M'} {γ : ℝ → M} {t : ℝ}
    (hg : MDifferentiableAt I I' g (γ t)) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hd : Function.Injective (mfderiv I I' g (γ t))) (h : mfderiv 𝓘(ℝ, ℝ) I γ t ≠ 0) :
    mfderiv 𝓘(ℝ, ℝ) I' (fun s => g (γ s)) t ≠ 0 := by
  intro h1
  have h2 : velocity I' (fun s => g (γ s)) t = 0 := by rw [velocity, h1]; rfl
  rw [velocity_comp_left rfl hg hγ] at h2
  have h3 : velocity I γ t = 0 := hd (h2.trans (map_zero (mfderiv I I' g (γ t))).symm)
  exact h ((velocity_eq_zero_iff γ t).1 h3)

/-- Three vectors stay linearly independent when the third is multiplied by a nonzero number. -/
theorem linearIndependent_scale_third {V : Type*} [AddCommGroup V] [Module ℝ V] {a b c : V}
    (h : LinearIndependent ℝ ![a, b, c]) {r : ℝ} (hr : r ≠ 0) :
    LinearIndependent ℝ ![a, b, r • c] := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg
  have h1 := h ![g 0, g 1, g 2 * r] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two] at hg ⊢
    rw [← hg]
    simp [mul_smul])
  intro i
  fin_cases i
  · simpa using h1 0
  · simpa using h1 1
  · simpa [hr] using h1 2

namespace MarkedSingularLink

/-! ### The image of a singular link and of its unfoldings -/

variable [IsManifold I' ∞ M'] [T2Space M'] [BoundarylessManifold I' M']

/-- The image of a singular link under a map `g` into a Hausdorff smooth manifold that is smooth,
injective and of injective differential on an open set `U` containing the singular link: every
component is followed by `g`, and the double points keep their numbers and their two
preimages. -/
def mapOn (K : MarkedSingularLink I M n k) (g : M → M') {U : Set M} (hU : IsOpen U)
    (hg : ContMDiffOn I I' ∞ g U) (hinj : Set.InjOn g U)
    (hd : ∀ x ∈ U, Function.Injective (mfderiv I I' g x)) (hK : ∀ i t, K i t ∈ U) :
    MarkedSingularLink I' M' n k :=
  MarkedSingularLink.mk
    (toFun := fun i t => g (K i t))
    (branch := K.branch)
    (contMDiff := fun i => hg.comp_contMDiff (K.contMDiff i) (hK i))
    (mfderiv_ne_zero := fun i t => mfderiv_comp_ne_zero_of_injective
      ((hg.contMDiffAt (hU.mem_nhds (hK i t))).mdifferentiableAt (by simp))
      ((K.contMDiff i).mdifferentiable (by simp) t) (hd _ (hK i t)) (K.mfderiv_ne_zero i t))
    (isInteriorPoint := fun _ _ => BoundarylessManifold.isInteriorPoint)
    (eq_iff := fun p q => (hinj.eq_iff (hK _ _) (hK _ _)).trans (K.eq_iff p q))
    (branch_injective := K.branch_injective)
    (transversal := fun j => linearIndependent_map_mfderiv (hd _ (hK _ _)) (K.transversal j) fun l => by
      have hgd : MDifferentiableAt I I' g (K (K.branch j true).1 (K.branch j true).2) :=
        (hg.contMDiffAt (hU.mem_nhds (hK _ _))).mdifferentiableAt (by simp)
      fin_cases l
      · exact velocity_comp_left rfl hgd
          ((K.contMDiff _).mdifferentiable (by simp) _)
      · exact velocity_comp_left (K.apply_branch j).symm hgd
          ((K.contMDiff _).mdifferentiable (by simp) _))

/-- The points of the image of a singular link are the images of its points. -/
@[simp] theorem mapOn_apply (K : MarkedSingularLink I M n k) (g : M → M') {U : Set M}
    (hU : IsOpen U)
    (hg : ContMDiffOn I I' ∞ g U) (hinj : Set.InjOn g U)
    (hd : ∀ x ∈ U, Function.Injective (mfderiv I I' g x)) (hK : ∀ i t, K i t ∈ U) (i : Fin n)
    (t : ℝ) : K.mapOn g hU hg hinj hd hK i t = g (K i t) := rfl

/-- The image of a singular link has the same preimages of the double points. -/
@[simp] theorem mapOn_branch (K : MarkedSingularLink I M n k) (g : M → M') {U : Set M}
    (hU : IsOpen U)
    (hg : ContMDiffOn I I' ∞ g U) (hinj : Set.InjOn g U)
    (hd : ∀ x ∈ U, Function.Injective (mfderiv I I' g x)) (hK : ∀ i t, K i t ∈ U) :
    (K.mapOn g hU hg hinj hd hK).branch = K.branch := rfl

/-- For a smooth injective immersion of the whole manifold, the image of a singular link taken
on the open set of all points is its image `K.map g`. -/
theorem mapOn_univ (K : MarkedSingularLink I M n k) (g : M → M') (hg : ContMDiff I I' ∞ g)
    (hinj : Function.Injective g) (hd : ∀ x, Function.Injective (mfderiv I I' g x)) :
    K.mapOn g isOpen_univ hg.contMDiffOn hinj.injOn (fun x _ => hd x) (fun _ _ => Set.mem_univ _) =
      K.map g hg hinj hd := rfl

namespace IsUnfolding

variable {K : MarkedSingularLink I M n k} {F : (Fin k → ℝ) → Fin n → ℝ → M}

/-- In an unfolding, the curve traced by a point of the circles as one coordinate of the
parameter varies is differentiable. -/
theorem mdifferentiableAt_update (hF : K.IsUnfolding F) (u : Fin k → ℝ) (j : Fin k) (i : Fin n)
    (t s₀ : ℝ) : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => F (Function.update u j s) i t) s₀ :=
  Knot.mdifferentiableAt_update (f := fun x : (Fin k → ℝ) × ℝ => F x.1 i x.2) (hF.1 i) u j t s₀

/-- On the wall `u j = 0` the two preimages of the `j`-th double point have the same image under
the member `F u` of an unfolding. -/
theorem apply_branch (hF : K.IsUnfolding F) {u : Fin k → ℝ} {j : Fin k} (hu : u j = 0) :
    F u (K.branch j false).1 (K.branch j false).2 = F u (K.branch j true).1 (K.branch j true).2 :=
  (hF.eq_iff u _ _).2 (Or.inr ⟨j, false, hu, SameParam.refl _, SameParam.refl _⟩)

/-- **The image of an unfolding.**  Let `g` be a map that is smooth, injective and of injective
differential on an open set `U`.  If all the members of an unfolding `F` of the singular link `K`
lie in `U`, then `u ↦ g ∘ F u` is an unfolding of the image `K.mapOn g` of `K`. -/
theorem mapOn (hF : K.IsUnfolding F) (g : M → M') {U : Set M} (hU : IsOpen U)
    (hg : ContMDiffOn I I' ∞ g U) (hinj : Set.InjOn g U)
    (hd : ∀ x ∈ U, Function.Injective (mfderiv I I' g x)) (hK : ∀ i t, K i t ∈ U)
    (hFU : ∀ u i t, F u i t ∈ U) :
    (K.mapOn g hU hg hinj hd hK).IsUnfolding fun u i t => g (F u i t) := by
  have hgd : ∀ x ∈ U, MDifferentiableAt I I' g x := fun x hx =>
    (hg.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  refine ⟨fun i => hg.comp_contMDiff (hF.1 i) fun x => hFU x.1 i x.2,
    fun i t => congrArg g (hF.apply_zero i t),
    fun u i t => mfderiv_comp_ne_zero_of_injective (hgd _ (hFU u i t))
      ((hF.contMDiff u i).mdifferentiable (by simp) t) (hd _ (hFU u i t))
      (hF.mfderiv_ne_zero u i t),
    fun u p q => (hinj.eq_iff (hFU _ _ _) (hFU _ _ _)).trans (hF.eq_iff u p q),
    fun u j hu => ?_⟩
  have hu0 : Function.update u j 0 = u := by rw [← hu, Function.update_eq_self]
  have hx1 : F (Function.update u j 0) (K.branch j true).1 (K.branch j true).2 =
      F u (K.branch j true).1 (K.branch j true).2 := by rw [hu0]
  have hx2 : F (Function.update u j 0) (K.branch j false).1 (K.branch j false).2 =
      F u (K.branch j true).1 (K.branch j true).2 := by rw [hu0, hF.apply_branch hu]
  refine linearIndependent_map_mfderiv
    (hd (F u (K.branch j true).1 (K.branch j true).2) (hFU u _ _)) (hF.linearIndependent u j hu)
    fun l => ?_
  fin_cases l
  · exact velocity_comp_left rfl (hgd _ (hFU u _ _))
      ((hF.contMDiff u _).mdifferentiable (by simp) _)
  · exact velocity_comp_left (hF.apply_branch hu) (hgd _ (hFU u _ _))
      ((hF.contMDiff u _).mdifferentiable (by simp) _)
  · have e1 := velocity_comp_left (f := g) (I' := I')
      (γ := fun s => F (Function.update u j s) (K.branch j true).1 (K.branch j true).2) (t := 0)
      hx1 (hgd _ (hFU u _ _)) (hF.mdifferentiableAt_update u j _ _ 0)
    have e2 := velocity_comp_left (f := g) (I' := I')
      (γ := fun s => F (Function.update u j s) (K.branch j false).1 (K.branch j false).2) (t := 0)
      hx2 (hgd _ (hFU u _ _)) (hF.mdifferentiableAt_update u j _ _ 0)
    show velocity I' (fun s => g (F (Function.update u j s) (K.branch j true).1
          (K.branch j true).2)) 0 -
        velocity I' (fun s => g (F (Function.update u j s) (K.branch j false).1
          (K.branch j false).2)) 0 = _
    rw [e1, e2]
    exact (map_sub (mfderiv I I' g (F u (K.branch j true).1 (K.branch j true).2)) _ _).symm

/-! ### Changing the parameters of an unfolding -/

/-- **A change of the coordinates of the parameter.**  An unfolding `F` stays an unfolding of the
same singular link when every coordinate of its parameter is run through a smooth function `ϑ`
that vanishes at `0` only and has a nonzero derivative at `0`: the member at `u` of the new
family is the member of `F` at `(ϑ (u j))_j`. -/
theorem comp_coord (hF : K.IsUnfolding F) {ϑ : ℝ → ℝ} (hϑ : ContDiff ℝ ∞ ϑ)
    (h0 : ∀ s, ϑ s = 0 ↔ s = 0) {c : ℝ} (hc : c ≠ 0) (hd : HasDerivAt ϑ c 0) :
    K.IsUnfolding fun u => F fun j => ϑ (u j) := by
  have hϑ0 : ϑ 0 = 0 := (h0 0).2 rfl
  refine ⟨fun i => ?_, fun i t => ?_, fun u i t => hF.mfderiv_ne_zero _ i t, fun u p q => ?_,
    fun u l hl => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun u : Fin k → ℝ => fun j => ϑ (u j) :=
      contDiff_pi.2 fun j => hϑ.comp (contDiff_apply ℝ ℝ j)
    have h2 : ContMDiff (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) ∞
        fun x : (Fin k → ℝ) × ℝ => ((fun j => ϑ (x.1 j)), x.2) :=
      (h1.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact (hF.1 i).comp h2
  · have h1 : (fun j => ϑ ((0 : Fin k → ℝ) j)) = 0 := funext fun j => hϑ0
    show F (fun j => ϑ ((0 : Fin k → ℝ) j)) i t = K i t
    rw [h1]
    exact hF.apply_zero i t
  · rw [hF.eq_iff (fun j => ϑ (u j)) p q]
    simp only [h0]
  · have h := hF.linearIndependent (fun j => ϑ (u j)) l ((h0 _).2 hl)
    have hupd : ∀ s : ℝ, (fun j => ϑ (Function.update u l s j)) =
        Function.update (fun j => ϑ (u j)) l (ϑ s) := by
      intro s
      funext j
      by_cases hj : j = l
      · subst hj
        simp
      · simp [Function.update_of_ne hj]
    have hvel : ∀ (i : Fin n) (t : ℝ),
        velocity I (fun s => F (fun j => ϑ (Function.update u l s j)) i t) 0 =
          c • (velocity I (fun s => F (Function.update (fun j => ϑ (u j)) l s) i t) 0 : E) := by
      intro i t
      have e := velocity_comp_of_hasDerivAt (I := I)
        (γ := fun s => F (Function.update (fun j => ϑ (u j)) l s) i t) (φ := ϑ) (t := 0)
        (hF.mdifferentiableAt_update _ l i t _) hd
      rw [hϑ0] at e
      rw [← e]
      congr 1
      funext s
      rw [hupd]
    rw [hvel, hvel, ← smul_sub]
    exact linearIndependent_scale_third h hc

/-! ### Isotopies between the members of an unfolding -/

/-- **Members of an unfolding in one orthant are isotopic.**  Two members of an unfolding whose
parameters have no vanishing coordinate and have, coordinate by coordinate, the same signs are
isotopic links: all the points of the segment between the two parameters are links. -/
theorem isotopic_link (hF : K.IsUnfolding F) {u u' : Fin k → ℝ} (hu : ∀ j, u j ≠ 0)
    (hu' : ∀ j, u' j ≠ 0) (h : ∀ j, 0 < u j * u' j) :
    (hF.link u hu).IsotopicB (hF.link u' hu') := by
  have hw : ∀ (s : ℝ) (j : Fin k), u j + Real.smoothTransition s * (u' j - u j) ≠ 0 := by
    intro s j h0
    have h1 := Real.smoothTransition.nonneg s
    have h2 := Real.smoothTransition.le_one s
    have h3 : 0 < u j * u j := mul_self_pos.2 (hu j)
    have h4 : u j * (u j + Real.smoothTransition s * (u' j - u j)) = 0 := by rw [h0, mul_zero]
    nlinarith [h j, mul_nonneg h1 (h j).le, mul_nonneg (sub_nonneg.2 h2) h3.le]
  have hsmooth : ContDiff ℝ ∞ fun s : ℝ => fun j => u j + Real.smoothTransition s * (u' j - u j) :=
    contDiff_pi.2 fun j => contDiff_const.add (Real.smoothTransition.contDiff.mul contDiff_const)
  refine ⟨fun s => hF.link (fun j => u j + Real.smoothTransition s * (u' j - u j)) (hw s),
    fun i => ?_, ?_, ?_⟩
  · have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Fin k → ℝ).prod 𝓘(ℝ, ℝ)) ∞
        fun p : ℝ × ℝ => ((fun j => u j + Real.smoothTransition p.1 * (u' j - u j)), p.2) :=
      (hsmooth.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact (hF.1 i).comp h2
  · ext i t
    simp [Real.smoothTransition.zero]
  · ext i t
    simp [Real.smoothTransition.one]

/-! ### Missing a point -/

/-- **Small members of an unfolding miss a point off the singular link.**  If the point `q` does
not lie on the singular link `K`, then there is `η > 0` such that no member `F u` of an unfolding
of `K` with all `|u j| ≤ η` passes through `q`. -/
theorem exists_forall_abs_le_ne [T1Space M] (hF : K.IsUnfolding F) {q : M}
    (hq : ∀ i t, K i t ≠ q) :
    ∃ η : ℝ, 0 < η ∧ ∀ u : Fin k → ℝ, (∀ j, |u j| ≤ η) → ∀ i t, F u i t ≠ q := by
  have hopen : ∀ i, IsOpen {x : (Fin k → ℝ) × ℝ | F x.1 i x.2 ≠ q} := fun i =>
    isOpen_compl_singleton.preimage (hF.1 i).continuous
  have hsub : ∀ i, ({0} : Set (Fin k → ℝ)) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) ⊆
      {x : (Fin k → ℝ) × ℝ | F x.1 i x.2 ≠ q} := by
    rintro i ⟨u, t⟩ ⟨hu, -⟩
    have hu' : u = 0 := hu
    show F u i t ≠ q
    rw [hu', hF.apply_zero]
    exact hq i t
  choose V W hV _ h0V hIW hVW using fun i =>
    generalized_tube_lemma isCompact_singleton isCompact_Icc (hopen i) (hsub i)
  have hmem : (⋂ i, V i) ∈ nhds (0 : Fin k → ℝ) :=
    Filter.iInter_mem.2 fun i => (hV i).mem_nhds (h0V i rfl)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hmem
  refine ⟨δ / 2, half_pos hδ, fun u hu i t => ?_⟩
  have hu' : u ∈ Metric.ball (0 : Fin k → ℝ) δ := by
    rw [mem_ball_zero_iff]
    have h1 : ‖u‖ ≤ δ / 2 := (pi_norm_le_iff_of_nonneg (half_pos hδ).le).2 fun j => by
      rw [Real.norm_eq_abs]
      exact hu j
    linarith
  obtain ⟨t', ht', htt'⟩ := (hF.periodic u i).exists_mem_Ico₀ Real.two_pi_pos t
  rw [htt']
  exact hVW i (Set.mk_mem_prod (Set.mem_iInter.1 (hball hu') i)
    (hIW i (Set.Ico_subset_Icc_self ht')))

end IsUnfolding

end MarkedSingularLink

end Knot
