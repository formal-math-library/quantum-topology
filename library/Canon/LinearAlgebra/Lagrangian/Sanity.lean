/-
Tests for Lagrangian submodules.
-/
import Canon.Algebra.Lie.ManinPair
import Canon.LinearAlgebra.Lagrangian
import Canon.Lemmas.LinearAlgebra.Lagrangian
import Canon.LinearAlgebra.MaslovIndex.Sanity
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tests for Lagrangian submodules

* for an alternating form the Lagrangian submodules are the submodules equal to their orthogonal;
* in a symplectic vector space, with a non-degenerate alternating form, they are the totally
  isotropic subspaces of half the dimension, and this is the dimension of every one of them;
* every totally isotropic submodule lies in a Lagrangian one, so Lagrangian submodules exist;
* in the symplectic plane the Lagrangian subspaces are the lines: the two axes and the diagonal,
  whose Maslov index is computed in the tests of the Maslov index, are Lagrangian, the zero
  subspace and the plane are not;
* the product of two Lagrangian subspaces is Lagrangian for the orthogonal sum of two alternating
  forms, and the diagonal of the plane is a Lagrangian subspace of the sum of the symplectic plane
  and its opposite which is not such a product;
* in an orthogonal sum of any number of submodules, as in the first homology of a surface with
  several components, the sums of Lagrangian submodules of the summands are the Lagrangian
  submodules that are the sum of their parts;
* outside symplectic spaces: for the zero form only the whole module is Lagrangian, and for the
  multiplication of real numbers, a definite form, only the zero subspace is Lagrangian, although
  it is not equal to its orthogonal.
* an isomorphism of forms carries Lagrangian submodules to Lagrangian submodules;
* the standard symplectic form on `Kⁿ × Kⁿ` over a commutative ring is alternating and
  non-degenerate; the two factors are Lagrangian, the graph of a matrix is Lagrangian exactly
  when the matrix is symmetric, and in dimension four an isotropic line is not Lagrangian; over a
  field its Lagrangian subspaces are the totally isotropic subspaces of dimension `n`.
-/

namespace LinearMap.BilinForm

open Module

section General

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {β : LinearMap.BilinForm R V} {L : Submodule R V}

/-- For an alternating form the Lagrangian submodules are the submodules equal to their
orthogonal. -/
theorem isLagrangian_iff_orthogonal_eq (hβ : β.IsAlt) :
    β.IsLagrangianB L ↔ β.orthogonal L = L :=
  hβ.isLagrangian_iff_orthogonal_eq

/-- For an alternating form a submodule is Lagrangian exactly when its vectors are the vectors
orthogonal to it. -/
theorem isLagrangian_iff_forall_mem_iff (hβ : β.IsAlt) :
    β.IsLagrangianB L ↔ ∀ a, a ∈ L ↔ ∀ b ∈ L, β a b = 0 :=
  hβ.isLagrangian_iff

/-- A Lagrangian submodule is totally isotropic. -/
theorem IsLagrangianB.isotropic (h : β.IsLagrangianB L) : ∀ a ∈ L, ∀ b ∈ L, β a b = 0 :=
  fun _ ha _ hb => h.apply_eq_zero ha hb

/-- A Lagrangian submodule is not properly contained in a totally isotropic submodule. -/
theorem IsLagrangianB.eq_of_le (h : β.IsLagrangianB L) {L' : Submodule R V} (hL : L ≤ L')
    (hL' : ∀ a ∈ L', ∀ b ∈ L', β a b = 0) : L' = L :=
  le_antisymm (h.2 L' hL hL') hL

/-- Two Lagrangian submodules, one contained in the other, are equal. -/
theorem IsLagrangianB.eq_of_le_of_isLagrangian {L' : Submodule R V} (h : β.IsLagrangianB L)
    (h' : β.IsLagrangianB L') (hL : L ≤ L') : L = L' :=
  (h.eq_of_le hL h'.1).symm

/-- Every totally isotropic submodule is contained in a Lagrangian submodule. -/
theorem exists_isLagrangian_ge (hL : ∀ a ∈ L, ∀ b ∈ L, β a b = 0) :
    ∃ L' : Submodule R V, L ≤ L' ∧ β.IsLagrangianB L' := by
  have hchain : ∀ c ⊆ {N : Submodule R V | L ≤ N ∧ ∀ a ∈ N, ∀ b ∈ N, β a b = 0},
      IsChain (· ≤ ·) c → ∀ y ∈ c,
        ∃ ub ∈ {N : Submodule R V | L ≤ N ∧ ∀ a ∈ N, ∀ b ∈ N, β a b = 0}, ∀ z ∈ c, z ≤ ub := by
    intro c hc hchain y hy
    have hne : c.Nonempty := ⟨y, hy⟩
    have hdir : DirectedOn (· ≤ ·) c := hchain.directedOn
    refine ⟨sSup c, ⟨(hc hy).1.trans (le_sSup hy), fun a ha b hb => ?_⟩, fun N hN => le_sSup hN⟩
    obtain ⟨N₁, hN₁, ha⟩ := (Submodule.mem_sSup_of_directed hne hdir).1 ha
    obtain ⟨N₂, hN₂, hb⟩ := (Submodule.mem_sSup_of_directed hne hdir).1 hb
    obtain ⟨N, hN, h₁, h₂⟩ := hdir N₁ hN₁ N₂ hN₂
    exact (hc hN).2 a (h₁ ha) b (h₂ hb)
  obtain ⟨M, hLM, hM⟩ := zorn_le_nonempty₀ _ hchain L ⟨le_rfl, hL⟩
  exact ⟨M, hLM, hM.prop.2, fun L' hML' hL' => hM.le_of_ge ⟨hM.prop.1.trans hML', hL'⟩ hML'⟩

/-- Every module with a bilinear form has a Lagrangian submodule. -/
theorem exists_isLagrangian (β : LinearMap.BilinForm R V) :
    ∃ L : Submodule R V, β.IsLagrangianB L := by
  obtain ⟨L, -, hL⟩ := exists_isLagrangian_ge (β := β) (L := ⊥) fun a ha b _ => by
    rw [(Submodule.mem_bot R).1 ha, map_zero, LinearMap.zero_apply]
  exact ⟨L, hL⟩

/-- For the zero form only the whole module is Lagrangian. -/
theorem isLagrangian_zero_iff : (0 : LinearMap.BilinForm R V).IsLagrangianB L ↔ L = ⊤ :=
  ⟨fun h => top_le_iff.1 (h.2 ⊤ le_top fun _ _ _ _ => rfl),
    fun h => h ▸ ⟨fun _ _ _ _ => rfl, fun _ _ _ => le_top⟩⟩

/-- For a form without isotropic vectors other than zero, only the zero submodule is
Lagrangian. -/
theorem isLagrangian_iff_eq_bot_of_anisotropic (hβ : ∀ x, β x x = 0 → x = 0) :
    β.IsLagrangianB L ↔ L = ⊥ := by
  refine ⟨fun h => (Submodule.eq_bot_iff L).2 fun x hx => hβ x (h.1 x hx x hx), ?_⟩
  rintro rfl
  refine ⟨fun a ha b _ => ?_, fun L' _ hL' x hx => ?_⟩
  · rw [(Submodule.mem_bot R).1 ha, map_zero, LinearMap.zero_apply]
  · rw [hβ x (hL' x hx x hx)]
    exact Submodule.zero_mem _

end General

section Symplectic

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {β : LinearMap.BilinForm K V} {L : Submodule K V}

/-- In a symplectic vector space of dimension `2n` every Lagrangian subspace has dimension
`n`. -/
theorem IsLagrangianB.finrank_eq (hβ : β.IsAlt) (hnd : β.Nondegenerate) {n : ℕ}
    (hV : finrank K V = 2 * n) (h : β.IsLagrangianB L) : finrank K L = n := by
  have := h.two_mul_finrank hβ hnd
  omega

/-- In a symplectic vector space the Lagrangian subspaces are the totally isotropic subspaces of
half the dimension. -/
theorem isLagrangian_iff_two_mul_finrank (hβ : β.IsAlt) (hnd : β.Nondegenerate) :
    β.IsLagrangianB L ↔ (∀ a ∈ L, ∀ b ∈ L, β a b = 0) ∧ 2 * finrank K L = finrank K V :=
  ⟨fun h => ⟨h.1, h.two_mul_finrank hβ hnd⟩,
    fun h => isLagrangian_of_two_mul_finrank hnd h.1 h.2⟩

/-- A symplectic vector space has even dimension. -/
theorem even_finrank_of_isAlt_of_nondegenerate (hβ : β.IsAlt) (hnd : β.Nondegenerate) :
    Even (finrank K V) := by
  obtain ⟨L, hL⟩ := exists_isLagrangian β
  exact ⟨finrank K L, by rw [← hL.two_mul_finrank hβ hnd, two_mul]⟩

end Symplectic

section Plane

/-- The standard symplectic form of the plane is alternating. -/
theorem planeForm_isAlt : planeForm.IsAlt :=
  planeForm_self

/-- The standard symplectic form of the plane is non-degenerate. -/
theorem planeForm_nondegenerate : planeForm.Nondegenerate := by
  refine (LinearMap.IsAlt.isRefl planeForm_isAlt).nondegenerate_iff_separatingLeft.2 fun x hx => ?_
  have h1 := hx (0, 1)
  have h2 := hx (1, 0)
  simp only [planeForm_apply, mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero] at h1 h2
  exact Prod.ext h1 h2

/-- The plane has dimension two. -/
theorem finrank_symplecticPlane : finrank ℝ (ℝ × ℝ) = 2 := by
  simp

/-- In the symplectic plane the Lagrangian subspaces are the lines. -/
theorem isLagrangian_planeForm_iff {L : Submodule ℝ (ℝ × ℝ)} :
    planeForm.IsLagrangianB L ↔ finrank ℝ L = 1 := by
  rw [isLagrangian_iff_two_mul_finrank planeForm_isAlt planeForm_nondegenerate,
    finrank_symplecticPlane]
  refine ⟨fun h => by omega, fun h => ⟨fun a ha b hb => ?_, by omega⟩⟩
  obtain ⟨v, -, hv⟩ := finrank_eq_one_iff'.1 h
  obtain ⟨r, hr⟩ := hv ⟨a, ha⟩
  obtain ⟨s, hs⟩ := hv ⟨b, hb⟩
  have ha' : a = r • (v : ℝ × ℝ) := by rw [← Submodule.coe_smul, hr]
  have hb' : b = s • (v : ℝ × ℝ) := by rw [← Submodule.coe_smul, hs]
  rw [ha', hb']
  simp only [map_smul, LinearMap.smul_apply, planeForm_self, smul_zero]

/-- The line spanned by a non-zero vector of the symplectic plane is Lagrangian. -/
theorem isLagrangian_planeForm_span {v : ℝ × ℝ} (hv : v ≠ 0) :
    planeForm.IsLagrangianB (Submodule.span ℝ {v}) :=
  isLagrangian_planeForm_iff.2 (finrank_span_singleton hv)

/-- The horizontal axis of the symplectic plane is Lagrangian. -/
theorem isLagrangian_planeForm_horizontal :
    planeForm.IsLagrangianB (Submodule.span ℝ {((1, 0) : ℝ × ℝ)}) :=
  isLagrangian_planeForm_span (by simp)

/-- The vertical axis of the symplectic plane is Lagrangian. -/
theorem isLagrangian_planeForm_vertical :
    planeForm.IsLagrangianB (Submodule.span ℝ {((0, 1) : ℝ × ℝ)}) :=
  isLagrangian_planeForm_span (by simp)

/-- The diagonal of the symplectic plane is Lagrangian. -/
theorem isLagrangian_planeForm_diagonal :
    planeForm.IsLagrangianB (Submodule.span ℝ {((1, 1) : ℝ × ℝ)}) :=
  isLagrangian_planeForm_span (by simp)

/-- The zero subspace of the symplectic plane is totally isotropic but not Lagrangian. -/
theorem not_isLagrangian_planeForm_bot : ¬planeForm.IsLagrangianB (⊥ : Submodule ℝ (ℝ × ℝ)) := by
  rw [isLagrangian_planeForm_iff, finrank_bot]
  exact zero_ne_one

/-- The symplectic plane is not a Lagrangian subspace of itself. -/
theorem not_isLagrangian_planeForm_top : ¬planeForm.IsLagrangianB (⊤ : Submodule ℝ (ℝ × ℝ)) := by
  rw [isLagrangian_planeForm_iff, finrank_top, finrank_symplecticPlane]
  norm_num

/-- For the multiplication of real numbers, a symmetric definite form, the only Lagrangian
subspace is zero. -/
theorem isLagrangian_mul_iff {L : Submodule ℝ ℝ} :
    IsLagrangianB (LinearMap.mul ℝ ℝ) L ↔ L = ⊥ :=
  isLagrangian_iff_eq_bot_of_anisotropic fun x hx => by
    simpa using hx

/-- For the multiplication of real numbers the Lagrangian subspace is not equal to its
orthogonal, which is the whole line: the two descriptions of Lagrangian subspaces agree for
alternating forms only. -/
theorem orthogonal_bot_mul :
    orthogonal (LinearMap.mul ℝ ℝ) (⊥ : Submodule ℝ ℝ) ≠ ⊥ := by
  rw [orthogonal_bot]
  exact top_ne_bot

end Plane

section Transport

variable {R V V' : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid V']
  [Module R V'] {β : LinearMap.BilinForm R V} {β' : LinearMap.BilinForm R V'}
  {L : Submodule R V}

/-- The image of a Lagrangian submodule under a linear isomorphism that carries the form `β` to
the form `β'` is Lagrangian for `β'`; so the automorphisms preserving a form permute its
Lagrangian submodules. -/
theorem IsLagrangianB.map (h : β.IsLagrangianB L) (e : V ≃ₗ[R] V')
    (he : ∀ x y, β' (e x) (e y) = β x y) : β'.IsLagrangianB (L.map (e : V →ₗ[R] V')) := by
  refine ⟨?_, fun L' hL hL' a ha => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (he x y).trans (h.1 x hx y hy)
  · have hle : L ≤ L'.comap (e : V →ₗ[R] V') := fun x hx => hL ⟨x, hx, rfl⟩
    have hmem : e.symm a ∈ L := by
      refine h.2 _ hle (fun x hx y hy => ?_) ?_
      · exact (he x y).symm.trans (hL' _ hx _ hy)
      · change e (e.symm a) ∈ L'
        rwa [e.apply_symm_apply]
    exact ⟨e.symm a, hmem, e.apply_symm_apply a⟩

end Transport

section OrthogonalSum

variable {R V₁ V₂ : Type*} [CommRing R] [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂]
  [Module R V₂] {β₁ : LinearMap.BilinForm R V₁} {β₂ : LinearMap.BilinForm R V₂}
  {L₁ : Submodule R V₁} {L₂ : Submodule R V₂}

/-- The product of two Lagrangian submodules is Lagrangian for the orthogonal sum of two
alternating forms, the form `((x₁, x₂), (y₁, y₂)) ↦ β₁ x₁ y₁ + β₂ x₂ y₂` on the product. -/
theorem IsLagrangianB.prod (h₁ : β₁.IsAlt) (h₂ : β₂.IsAlt) (hL₁ : β₁.IsLagrangianB L₁)
    (hL₂ : β₂.IsLagrangianB L₂) :
    IsLagrangianB (β₁.compl₁₂ (LinearMap.fst R V₁ V₂) (LinearMap.fst R V₁ V₂) +
      β₂.compl₁₂ (LinearMap.snd R V₁ V₂) (LinearMap.snd R V₁ V₂)) (L₁.prod L₂) := by
  have halt : IsAlt (β₁.compl₁₂ (LinearMap.fst R V₁ V₂) (LinearMap.fst R V₁ V₂) +
      β₂.compl₁₂ (LinearMap.snd R V₁ V₂) (LinearMap.snd R V₁ V₂)) := fun x => by
    simp [h₁.self_eq_zero, h₂.self_eq_zero]
  refine (IsAlt.isLagrangian_iff halt).2 fun a => ?_
  rw [Submodule.mem_prod, hL₁.mem_iff h₁, hL₂.mem_iff h₂]
  constructor
  · rintro ⟨ha₁, ha₂⟩ b hb
    simp [ha₁ b.1 hb.1, ha₂ b.2 hb.2]
  · intro h
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · have := h (b, 0) ⟨hb, L₂.zero_mem⟩
      simpa using this
    · have := h (0, b) ⟨L₁.zero_mem, hb⟩
      simpa using this

end OrthogonalSum

section Summands

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {β : LinearMap.BilinForm R V} {L : Submodule R V} {W : ι → Submodule R V}

/-- **Several components.**  Let the alternating form `β` make `V` the orthogonal sum of the
submodules `W i`, as the intersection form of a closed surface does with its first homology and
those of its connected components.  On a surface Andersen and Ueno call only the sums of Lagrangian
submodules of the `W i` Lagrangian (`BordismB.ClosedOrientedManifold.IsHomologyLagrangian`): these
are the Lagrangian submodules of `V` that are the sum of their parts in the `W i`. -/
theorem exists_isLagrangian_summands_iff (hβ : β.IsAlt) (hW : ⨆ i, W i = ⊤)
    (horth : Pairwise fun i j => ∀ x ∈ W i, ∀ y ∈ W j, β x y = 0) :
    (∃ M : ∀ i, Submodule R (W i), (∀ i, (β.restrict (W i)).IsLagrangianB (M i)) ∧
        L = ⨆ i, (M i).map (W i).subtype) ↔
      β.IsLagrangianB L ∧ L = ⨆ i, L ⊓ W i := by
  constructor
  · rintro ⟨M, hM, rfl⟩
    have hle : ∀ i, ∀ x ∈ M i, (x : V) ∈ ⨆ i, (M i).map (W i).subtype := fun i x hx =>
      Submodule.mem_iSup_of_mem i ⟨x, hx, rfl⟩
    refine ⟨isLagrangian_of_forall_mem_iff fun a => ⟨fun ha b hb => ?_, fun ha => ?_⟩,
      le_antisymm (iSup_mono fun i => le_inf (le_iSup (fun i => (M i).map (W i).subtype) i)
        (Submodule.map_subtype_le _ _))
        (iSup_le fun i => inf_le_left)⟩
    · refine Submodule.iSup_induction _ (motive := fun a => β a b = 0) ha ?_
        (LinearMap.map_zero₂ β b) fun _ _ h₁ h₂ => by rw [LinearMap.map_add₂, h₁, h₂, add_zero]
      rintro i _ ⟨x, hx, rfl⟩
      refine Submodule.iSup_induction _ (motive := fun b => β x b = 0) hb ?_
        (map_zero _) fun _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero]
      rintro j _ ⟨y, hy, rfl⟩
      obtain rfl | h := eq_or_ne i j
      · exact (hM i).1 x hx y hy
      · exact horth h x x.2 y y.2
    · obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp W a).1 (hW ▸ Submodule.mem_top)
      refine Submodule.sum_mem _ fun i _ => hle i ⟨f i, hf i⟩ ?_
      refine IsLagrangianB.mem_of_forall_apply_eq_zero (β := β.restrict (W i)) (fun x => hβ x)
        (hM i) fun y hy => ?_
      have h := ha y (hle i y hy)
      rwa [Finsupp.sum, map_sum, LinearMap.sum_apply, Finset.sum_eq_single i
        (fun j _ hj => horth hj _ (hf j) _ y.2)
        fun hi => by rw [Finsupp.notMem_support_iff.1 hi, LinearMap.map_zero₂]] at h
  · rintro ⟨hL, hsplit⟩
    refine ⟨fun i => L.comap (W i).subtype, fun i => isLagrangian_of_forall_mem_iff fun a =>
      ⟨fun ha b hb => hL.1 a ha b hb, fun ha => ?_⟩, ?_⟩
    · refine hL.mem_of_forall_apply_eq_zero hβ fun b hb => ?_
      rw [hsplit] at hb
      refine Submodule.iSup_induction _ (motive := fun b => β a b = 0) hb (fun j b' hb' => ?_)
        (map_zero _) fun _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero]
      obtain rfl | h := eq_or_ne i j
      · exact ha ⟨b', hb'.2⟩ hb'.1
      · exact horth h a a.2 b' hb'.2
    · simpa only [Submodule.map_comap_subtype, inf_comm] using hsplit

end Summands

section Diagonal

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {β : LinearMap.BilinForm R V}

/-- A Lagrangian submodule of an orthogonal sum need not be a product.  For a form `β` whose
only vector orthogonal to everything is zero, the diagonal `{(x, x)}` is Lagrangian for the
orthogonal sum of `β` and its opposite `-β`. -/
theorem isLagrangian_graph_id (hβ : ∀ x, (∀ y, β x y = 0) → x = 0) :
    IsLagrangianB (β.compl₁₂ (LinearMap.fst R V V) (LinearMap.fst R V V) -
      β.compl₁₂ (LinearMap.snd R V V) (LinearMap.snd R V V))
        (LinearMap.id : V →ₗ[R] V).graph := by
  refine ⟨fun a ha b hb => ?_, fun L' hL hL' a ha => ?_⟩
  · rw [LinearMap.mem_graph_iff, LinearMap.id_apply] at ha hb
    simp [ha, hb]
  · rw [LinearMap.mem_graph_iff, LinearMap.id_apply]
    have h0 : a.1 - a.2 = 0 := hβ _ fun y => by
      have h := hL' a ha (y, y) (hL ((LinearMap.mem_graph_iff _ _).2 rfl))
      simpa [sub_eq_zero] using h
    exact (sub_eq_zero.1 h0).symm

/-- The diagonal of a non-zero module is not a product of two submodules. -/
theorem graph_id_ne_prod [Nontrivial V] (L₁ L₂ : Submodule R V) :
    (LinearMap.id : V →ₗ[R] V).graph ≠ L₁.prod L₂ := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have hxx : (x, x) ∈ L₁.prod L₂ := h ▸ (LinearMap.mem_graph_iff _ _).2 rfl
  have h0 : ((x, 0) : V × V) ∈ (LinearMap.id : V →ₗ[R] V).graph :=
    h ▸ (⟨hxx.1, L₂.zero_mem⟩ : ((x, 0) : V × V) ∈ L₁.prod L₂)
  rw [LinearMap.mem_graph_iff, LinearMap.id_apply] at h0
  exact hx h0.symm

/-- The diagonal of the plane is a Lagrangian subspace of the orthogonal sum of the symplectic
plane and its opposite, and it is not the product of two subspaces of the plane. -/
theorem isLagrangian_planeForm_graph_id :
    IsLagrangianB
        (planeForm.compl₁₂ (LinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) (LinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) -
          planeForm.compl₁₂ (LinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)) (LinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)))
        (LinearMap.id : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ).graph ∧
      ∀ L₁ L₂ : Submodule ℝ (ℝ × ℝ), (LinearMap.id : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ).graph ≠ L₁.prod L₂ :=
  ⟨isLagrangian_graph_id planeForm_nondegenerate.1, graph_id_ne_prod⟩

/-- The product of the horizontal axes is a Lagrangian subspace of the orthogonal sum of two
symplectic planes, a symplectic space of dimension four. -/
theorem isLagrangian_planeForm_prod_horizontal :
    IsLagrangianB
      (planeForm.compl₁₂ (LinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) (LinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)) +
        planeForm.compl₁₂ (LinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)) (LinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)))
      ((Submodule.span ℝ {((1, 0) : ℝ × ℝ)}).prod (Submodule.span ℝ {((1, 0) : ℝ × ℝ)})) :=
  IsLagrangianB.prod planeForm_isAlt planeForm_isAlt isLagrangian_planeForm_horizontal
    isLagrangian_planeForm_horizontal

end Diagonal

section Standard

variable (K : Type*) [CommRing K] (n : ℕ)

/-- The standard symplectic form on `Kⁿ × Kⁿ`: `ω ((p, q), (p', q')) = p ⬝ q' - q ⬝ p'`. -/
def stdSymplectic : LinearMap.BilinForm K ((Fin n → K) × (Fin n → K)) :=
  LinearMap.mk₂ K (fun x y => x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1)
    (fun x x' y => by simp only [Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
    (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]; ring)
    (fun c x y => by simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring)

variable {K n}

theorem stdSymplectic_apply (x y : (Fin n → K) × (Fin n → K)) :
    stdSymplectic K n x y = x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1 :=
  rfl

/-- The standard symplectic form is alternating. -/
theorem isAlt_stdSymplectic : (stdSymplectic K n).IsAlt := fun x => by
  rw [stdSymplectic_apply, dotProduct_comm, sub_self]

/-- The standard symplectic form is non-degenerate. -/
theorem nondegenerate_stdSymplectic : (stdSymplectic K n).Nondegenerate := by
  constructor
  · intro x hx
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have h := hx (0, Pi.single i 1)
      simpa [stdSymplectic_apply] using h
    · have h := hx (Pi.single i 1, 0)
      simpa [stdSymplectic_apply] using h
  · intro y hy
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · have h := hy (0, Pi.single i 1)
      simpa [stdSymplectic_apply] using h
    · have h := hy (Pi.single i 1, 0)
      simpa [stdSymplectic_apply] using h

/-- The first factor `Kⁿ × 0` is a Lagrangian submodule for the standard symplectic form, over
every commutative ring. -/
theorem isLagrangian_range_inl :
    (stdSymplectic K n).IsLagrangianB
      (LinearMap.range (LinearMap.inl K (Fin n → K) (Fin n → K))) := by
  refine ⟨?_, fun L' hL hL' a ha => ?_⟩
  · rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩
    simp [stdSymplectic_apply]
  · have hq : a.2 = 0 := by
      funext i
      have h := hL' (Pi.single i 1, 0) (hL ⟨Pi.single i 1, rfl⟩) a ha
      simpa [stdSymplectic_apply] using h
    exact ⟨a.1, Prod.ext rfl hq.symm⟩

/-- The second factor `0 × Kⁿ` is a Lagrangian submodule for the standard symplectic form. -/
theorem isLagrangian_range_inr :
    (stdSymplectic K n).IsLagrangianB
      (LinearMap.range (LinearMap.inr K (Fin n → K) (Fin n → K))) := by
  refine ⟨?_, fun L' hL hL' a ha => ?_⟩
  · rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩
    simp [stdSymplectic_apply]
  · have hq : a.1 = 0 := by
      funext i
      have h := hL' a ha (0, Pi.single i 1) (hL ⟨Pi.single i 1, rfl⟩)
      simpa [stdSymplectic_apply] using h
    exact ⟨a.2, Prod.ext hq.symm rfl⟩

/-- The zero submodule is totally isotropic but not Lagrangian in a standard symplectic space of
positive dimension: it is not maximal. -/
theorem not_isLagrangian_stdSymplectic_bot [Nontrivial K] :
    ¬ (stdSymplectic K (n + 1)).IsLagrangianB ⊥ := by
  intro h
  have hle := h.2 _ bot_le (isLagrangian_range_inl (K := K) (n := n + 1)).1
  have h0 : ((Pi.single 0 1, 0) : (Fin (n + 1) → K) × (Fin (n + 1) → K)) = 0 :=
    (Submodule.mem_bot K).1 (hle ⟨Pi.single 0 1, rfl⟩)
  have h1 := congrFun (congrArg Prod.fst h0) 0
  simp at h1

/-- The whole space is not Lagrangian in a standard symplectic space of positive dimension: the
form does not vanish on it. -/
theorem not_isLagrangian_stdSymplectic_top [Nontrivial K] :
    ¬ (stdSymplectic K (n + 1)).IsLagrangianB ⊤ := by
  intro h
  have h1 := h.1 (Pi.single 0 1, 0) Submodule.mem_top (0, Pi.single 0 1) Submodule.mem_top
  simp [stdSymplectic_apply] at h1

/-- A totally isotropic submodule need not be Lagrangian: in the standard symplectic space of
dimension four the line spanned by the first basis vector is totally isotropic, and it is not
Lagrangian, being properly contained in the totally isotropic plane `K² × 0`. -/
theorem not_isLagrangian_span_single [Nontrivial K] :
    (∀ a ∈ Submodule.span K {((Pi.single 0 1, 0) : (Fin 2 → K) × (Fin 2 → K))},
      ∀ b ∈ Submodule.span K {((Pi.single 0 1, 0) : (Fin 2 → K) × (Fin 2 → K))},
        stdSymplectic K 2 a b = 0) ∧
      ¬ (stdSymplectic K 2).IsLagrangianB
        (Submodule.span K {((Pi.single 0 1, 0) : (Fin 2 → K) × (Fin 2 → K))}) := by
  have hle : Submodule.span K {((Pi.single 0 1, 0) : (Fin 2 → K) × (Fin 2 → K))} ≤
      LinearMap.range (LinearMap.inl K (Fin 2 → K) (Fin 2 → K)) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 ⟨Pi.single 0 1, rfl⟩
  refine ⟨fun a ha b hb => isLagrangian_range_inl.1 a (hle ha) b (hle hb), fun h => ?_⟩
  have hmem := h.2 _ hle isLagrangian_range_inl.1
    (⟨Pi.single 1 1, rfl⟩ : ((Pi.single 1 1, 0) : (Fin 2 → K) × (Fin 2 → K)) ∈
      LinearMap.range (LinearMap.inl K (Fin 2 → K) (Fin 2 → K)))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  have h1 := congrFun (congrArg Prod.fst hc) 1
  simp at h1

end Standard

section Graph

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The graph `{(p, A p)}` of a square matrix `A` is Lagrangian for the standard symplectic form
exactly when `A` is symmetric. -/
theorem isLagrangian_graph_iff (A : Matrix (Fin n) (Fin n) K) :
    (stdSymplectic K n).IsLagrangianB A.mulVecLin.graph ↔ A.IsSymm := by
  constructor
  · intro h
    refine Matrix.IsSymm.ext fun i j => ?_
    have h1 := h.1 (Pi.single i 1, A.mulVec (Pi.single i 1))
      ((LinearMap.mem_graph_iff _ _).2 rfl) (Pi.single j 1, A.mulVec (Pi.single j 1))
      ((LinearMap.mem_graph_iff _ _).2 rfl)
    simp only [stdSymplectic_apply, Matrix.mulVec_single_one, single_one_dotProduct,
      dotProduct_single_one] at h1
    exact (sub_eq_zero.1 h1).symm
  · intro hA
    have hsymm : ∀ p p' : Fin n → K, p ⬝ᵥ A.mulVec p' = A.mulVec p ⬝ᵥ p' := by
      intro p p'
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq]
    refine ⟨fun a ha b hb => ?_, fun L' hL hL' a ha => ?_⟩
    · rw [LinearMap.mem_graph_iff, Matrix.mulVecLin_apply] at ha hb
      rw [stdSymplectic_apply, ha, hb, hsymm, sub_self]
    · rw [LinearMap.mem_graph_iff, Matrix.mulVecLin_apply]
      funext i
      have h := hL' (Pi.single i 1, A.mulVec (Pi.single i 1))
        (hL ((LinearMap.mem_graph_iff _ _).2 rfl)) a ha
      rw [stdSymplectic_apply, ← hsymm, single_one_dotProduct, single_one_dotProduct] at h
      exact sub_eq_zero.1 h

end Graph

section StandardField

variable {K : Type*} [Field K] {n : ℕ}

/-- The standard symplectic space `Kⁿ × Kⁿ` has dimension `2n`, and its Lagrangian subspaces are
the totally isotropic subspaces of dimension `n`. -/
theorem isLagrangian_stdSymplectic_iff (L : Submodule K ((Fin n → K) × (Fin n → K))) :
    (stdSymplectic K n).IsLagrangianB L ↔
      (∀ a ∈ L, ∀ b ∈ L, stdSymplectic K n a b = 0) ∧ finrank K L = n := by
  rw [isLagrangian_iff_two_mul_finrank isAlt_stdSymplectic nondegenerate_stdSymplectic]
  have hdim : finrank K ((Fin n → K) × (Fin n → K)) = 2 * n := by
    rw [Module.finrank_prod, Module.finrank_fin_fun]
    ring
  rw [hdim]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by omega⟩

end StandardField

end LinearMap.BilinForm

namespace ComplementaryLemmas.Lagrangian

/-- The Lagrangian subalgebras of Manin pairs are Lagrangian subspaces: for every non-degenerate
form a totally isotropic subspace of half the dimension is maximal among them. -/
theorem isLagrangianB_of_isLagrangian {K g : Type*} [Field K] [LieRing g] [LieAlgebra K g]
    [FiniteDimensional K g] {B : LinearMap.BilinForm K g} (hB : B.Nondegenerate)
    {a : LieSubalgebra K g} (h : a.IsLagrangian B) : B.IsLagrangianB a.toSubmodule :=
  LinearMap.BilinForm.isLagrangian_of_two_mul_finrank hB h.isotropic h.two_mul_finrank

end ComplementaryLemmas.Lagrangian
