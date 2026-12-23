import Canon.Lemmas.SingularHomology.CoverSquare
import Canon.Lemmas.SingularHomology.EulerUnion

/-!
# Sets with finitely generated homology in small neighbourhoods

The integral singular homology of a compact manifold is finitely generated, although a compact
set of a manifold need not have finitely generated homology itself.  The remedy is to study the
maps `H_k(V) → H_k(U)` induced by inclusions of open neighbourhoods `V ⊆ U` of a compact set `K`:
their images are finitely generated when `K` is small, and this passes to the union of two
compact sets by a chase in the Mayer–Vietoris sequence.

## Main definitions

* `SingularHomology.HasFiniteImage h n`: for an inclusion `h : V ⊆ U` of subsets of a space, the
  image of `H_k(V; ℤ) → H_k(U; ℤ)` is finitely generated for every `k`, and zero for `k ≥ n`.
* `SingularHomology.IsImageFinite K`: every open set `U` that contains `K` contains an open set
  `V ⊇ K` whose inclusion into `U` has finitely generated image in homology.

## Main results

* `SingularHomology.fg_map_of_chase`: the chase, for modules over a noetherian ring.
* `SingularHomology.isImageFinite_of_forall_isHomologyFinite`: a set with a basis of open
  neighbourhoods of finite type is image finite.
* `SingularHomology.HasFiniteImage.union`: the Mayer–Vietoris step for two pairs of open sets.
* `SingularHomology.IsImageFinite.union`: the union of two compact image finite sets with image
  finite intersection is image finite, in a Hausdorff space.
* `SingularHomology.exists_isHomologyFinite_of_isImageFinite_univ`: a space that is image
  finite in itself has homology of finite type.
-/

universe u

open CategoryTheory Set Topology AlgebraicTopology

namespace SingularHomology

/-- The integral singular homology `H_n(W; ℤ)` of a subspace `W` of a space. -/
noncomputable abbrev integralHomology {M : Type u} [TopologicalSpace M] (W : Set M) (n : ℕ) :
    ModuleCat.{u} ℤ :=
  subspaceHomology.{u, 0, u} (ModuleCat.of ℤ (ULift.{u} ℤ)) W n

/-- The map `H_n(V; ℤ) → H_n(U; ℤ)` of integral singular homology induced by an inclusion
`V ⊆ U` of subspaces. -/
noncomputable abbrev integralIncl {M : Type u} [TopologicalSpace M] {V U : Set M} (h : V ⊆ U)
    (n : ℕ) : integralHomology V n →ₗ[ℤ] integralHomology U n :=
  subspaceHomologyIncl.{u, 0, u} (ModuleCat.of ℤ (ULift.{u} ℤ)) h n

section Algebra

variable {R : Type*} [CommRing R] [IsNoetherianRing R] {B D E : Type*} [AddCommGroup B]
  [Module R B] [AddCommGroup D] [Module R D] [AddCommGroup E] [Module R E]

/-- A submodule of a finitely generated submodule of a module over a noetherian ring is finitely
generated. -/
theorem fg_of_le_of_fg {S T : Submodule R E} (hT : T.FG) (h : S ≤ T) : S.FG :=
  isNoetherian_submodule.1 (isNoetherian_of_fg_of_noetherian T hT) S h

/-- **The chase.**  Over a noetherian ring, let `δ` map the submodule `S` onto a finitely
generated module, and let `φ` map the part of `S` killed by `δ` into a finitely generated
submodule `T`.  Then `φ` maps `S` onto a finitely generated module. -/
theorem fg_map_of_chase (S : Submodule R B) (δ : B →ₗ[R] D) (φ : B →ₗ[R] E)
    (T : Submodule R E) (hδ : (S.map δ).FG) (hT : T.FG)
    (h : ∀ b ∈ S, δ b = 0 → φ b ∈ T) : (S.map φ).FG := by
  let g := δ.domRestrict S
  let ψ := T.mkQ ∘ₗ φ.domRestrict S
  have hker : LinearMap.ker g ≤ LinearMap.ker ψ := fun s hs =>
    (Submodule.Quotient.mk_eq_zero T).2 (h s s.2 hs)
  have hg : Module.Finite R (LinearMap.range g) := by
    rw [LinearMap.range_domRestrict]
    exact Module.Finite.iff_fg.2 hδ
  have hquot : Module.Finite R (S ⧸ LinearMap.ker g) :=
    Module.Finite.equiv g.quotKerEquivRange.symm
  have hψ : Module.Finite R (LinearMap.range ψ) := by
    rw [← Submodule.range_liftQ (LinearMap.ker g) ψ hker]
    infer_instance
  have hq : (S.map φ).map T.mkQ = LinearMap.range ψ := by
    rw [LinearMap.range_comp, LinearMap.range_domRestrict]
  have h1 : ((S.map φ).map T.mkQ).FG := by
    rw [hq]
    exact Module.Finite.iff_fg.1 hψ
  have h2 : (S.map φ ⊓ LinearMap.ker T.mkQ).FG := by
    rw [Submodule.ker_mkQ]
    exact fg_of_le_of_fg hT inf_le_right
  exact Submodule.fg_of_fg_map_of_fg_inf_ker T.mkQ h1 h2

end Algebra

section Definition

variable {M : Type u} [TopologicalSpace M]

/-- The inclusion `V ⊆ U` of subsets of a space has **finitely generated image in homology
below `n`**: the image of the map `H_k(V; ℤ) → H_k(U; ℤ)` of integral singular homology is a
finitely generated group for every `k`, and the map is zero for `k ≥ n`. -/
def HasFiniteImage {V U : Set M} (h : V ⊆ U) (n : ℕ) : Prop :=
  ∀ k, (LinearMap.range (integralIncl h k)).FG ∧ (n ≤ k → integralIncl h k = 0)

/-- The subset `K` of a space is **image finite**: every open set `U` that contains `K` contains
an open set `V` that contains `K` and whose inclusion into `U` has finitely generated image in
integral homology, zero from some degree on. -/
def IsImageFinite (K : Set M) : Prop :=
  ∀ U, IsOpen U → K ⊆ U → ∃ V, IsOpen V ∧ K ⊆ V ∧ ∃ (h : V ⊆ U) (n : ℕ), HasFiniteImage h n

namespace HasFiniteImage

variable {W V U U' : Set M} {n : ℕ}

/-- The bound on the degrees may be raised. -/
theorem mono {h : V ⊆ U} (hf : HasFiniteImage h n) {m : ℕ} (hm : n ≤ m) :
    HasFiniteImage h m :=
  fun k => ⟨(hf k).1, fun hk => (hf k).2 (hm.trans hk)⟩

/-- The source of an inclusion with finitely generated image may be shrunk. -/
theorem comp_left {h : V ⊆ U} (hf : HasFiniteImage h n) (hW : W ⊆ V) :
    HasFiniteImage (hW.trans h) n := by
  intro k
  have hc : integralIncl (hW.trans h) k = integralIncl h k ∘ₗ integralIncl hW k :=
    LinearMap.ext fun x => (subspaceHomologyIncl_incl _ hW h k x).symm
  refine ⟨?_, fun hk => ?_⟩
  · rw [hc]
    exact fg_of_le_of_fg (hf k).1 (LinearMap.range_comp_le_range _ _)
  · rw [hc, (hf k).2 hk, LinearMap.zero_comp]

/-- The target of an inclusion with finitely generated image may be enlarged. -/
theorem comp_right {h : V ⊆ U} (hf : HasFiniteImage h n) (hU : U ⊆ U') :
    HasFiniteImage (h.trans hU) n := by
  intro k
  have hc : integralIncl (h.trans hU) k = integralIncl hU k ∘ₗ integralIncl h k :=
    LinearMap.ext fun x => (subspaceHomologyIncl_incl _ h hU k x).symm
  refine ⟨?_, fun hk => ?_⟩
  · rw [hc, LinearMap.range_comp]
    exact (hf k).1.map _
  · rw [hc, (hf k).2 hk, LinearMap.comp_zero]

end HasFiniteImage

/-- An inclusion whose source has homology of finite type has finitely generated image in
homology. -/
theorem hasFiniteImage_of_isHomologyFinite {V U : Set M} (h : V ⊆ U) {n : ℕ}
    (hV : IsHomologyFinite V n) : HasFiniteImage h n := by
  intro k
  have := hV.1 k
  refine ⟨Module.Finite.iff_fg.1 (Module.Finite.range _), fun hk => ?_⟩
  have := hV.2 k hk
  exact LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- A set is image finite when every open set that contains it contains an open set of finite
type that contains it. -/
theorem isImageFinite_of_forall_isHomologyFinite {K : Set M}
    (h : ∀ U, IsOpen U → K ⊆ U → ∃ V, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ ∃ n, IsHomologyFinite V n) :
    IsImageFinite K := by
  intro U hU hKU
  obtain ⟨V, hV, hKV, hVU, n, hn⟩ := h U hU hKU
  exact ⟨V, hV, hKV, hVU, n, hasFiniteImage_of_isHomologyFinite hVU hn⟩

/-- The empty set is image finite. -/
theorem isImageFinite_empty : IsImageFinite (∅ : Set M) :=
  isImageFinite_of_forall_isHomologyFinite fun _ _ _ =>
    ⟨∅, isOpen_empty, empty_subset _, empty_subset _, 0,
      have : IsEmpty ↥(∅ : Set M) := ⟨fun x => x.2⟩
      isHomologyFinite_of_isEmpty⟩

/-- A set whose inclusion into itself has finitely generated image in homology has homology of
finite type. -/
theorem isHomologyFinite_of_hasFiniteImage_refl {V : Set M} {n : ℕ}
    (hf : HasFiniteImage (subset_refl V) n) : IsHomologyFinite V n := by
  have hid : ∀ k, integralIncl (subset_refl V) k = LinearMap.id := fun k =>
    subspaceHomologyMap_id _ V k
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · have h := (hf k).1
    rw [hid, LinearMap.range_id] at h
    exact Module.finite_def.2 h
  · have h := (hf k).2 hk
    rw [hid] at h
    exact ⟨fun x y => by
      rw [← LinearMap.id_apply (R := ℤ) x, ← LinearMap.id_apply (R := ℤ) y, h,
        LinearMap.zero_apply, LinearMap.zero_apply]⟩

/-- A space that is image finite as a subset of itself has homology of finite type. -/
theorem exists_isHomologyFinite_of_isImageFinite_univ (h : IsImageFinite (univ : Set M)) :
    ∃ n, IsHomologyFinite M n := by
  obtain ⟨V, -, hV, hVU, n, hn⟩ := h univ isOpen_univ subset_rfl
  obtain rfl := eq_univ_of_univ_subset hV
  exact ⟨n, (isHomologyFinite_of_hasFiniteImage_refl hn).of_homotopyEquiv
    (Homeomorph.Set.univ M).symm.toHomotopyEquiv⟩

end Definition

section Union

variable {M : Type u} [TopologicalSpace M]

/-- **The Mayer–Vietoris step.**  Let `V₁ ⊆ V'₁ ⊆ U` and `V₂ ⊆ V'₂ ⊆ U` be open sets.  If the
inclusions of `V'₁` and of `V'₂` into `U` and the inclusion of `V₁ ∩ V₂` into `V'₁ ∩ V'₂` have
finitely generated images in homology, then so has the inclusion of `V₁ ∪ V₂` into `U`. -/
theorem HasFiniteImage.union {V₁ V₂ V'₁ V'₂ U : Set M} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂)
    (hV'₁ : IsOpen V'₁) (hV'₂ : IsOpen V'₂) (h₁ : V₁ ⊆ V'₁) (h₂ : V₂ ⊆ V'₂) (hU₁ : V'₁ ⊆ U)
    (hU₂ : V'₂ ⊆ U) {n₁ n₂ n₁₂ : ℕ} (f₁ : HasFiniteImage hU₁ n₁) (f₂ : HasFiniteImage hU₂ n₂)
    (f₁₂ : HasFiniteImage (inter_subset_inter h₁ h₂) n₁₂) :
    HasFiniteImage ((union_subset_union h₁ h₂).trans (union_subset hU₁ hU₂))
      (max (max n₁ n₂) (n₁₂ + 1)) := by
  intro k
  have sq : IsCoverSquare (V₁ ∩ V₂) V₁ V₂ (V₁ ∪ V₂) := ⟨hV₁, hV₂, rfl, rfl⟩
  have sq' : IsCoverSquare (V'₁ ∩ V'₂) V'₁ V'₂ (V'₁ ∪ V'₂) := ⟨hV'₁, hV'₂, rfl, rfl⟩
  have hc : integralIncl ((union_subset_union h₁ h₂).trans (union_subset hU₁ hU₂)) k =
      integralIncl (union_subset hU₁ hU₂) k ∘ₗ integralIncl (union_subset_union h₁ h₂) k :=
    LinearMap.ext fun x => (subspaceHomologyIncl_incl _ (union_subset_union h₁ h₂)
      (union_subset hU₁ hU₂) k x).symm
  have hT : (LinearMap.range (integralIncl hU₁ k) ⊔ LinearMap.range (integralIncl hU₂ k)).FG :=
    (f₁ k).1.sup (f₂ k).1
  have hdiff : ∀ (a : integralHomology V'₁ k) (b : integralHomology V'₂ k),
      integralIncl (union_subset hU₁ hU₂) k
        (integralIncl sq'.left_subset k a - integralIncl sq'.right_subset k b) =
      integralIncl hU₁ k a - integralIncl hU₂ k b := fun a b => by
    rw [map_sub, subspaceHomologyIncl_incl, subspaceHomologyIncl_incl]
  have hmem : ∀ (a : integralHomology V'₁ k) (b : integralHomology V'₂ k),
      integralIncl (union_subset hU₁ hU₂) k
        (integralIncl sq'.left_subset k a - integralIncl sq'.right_subset k b) ∈
      LinearMap.range (integralIncl hU₁ k) ⊔ LinearMap.range (integralIncl hU₂ k) := fun a b => by
    rw [hdiff]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨a, rfl⟩)
      (Submodule.mem_sup_right ⟨b, rfl⟩)
  cases k with
  | zero =>
    refine ⟨fg_of_le_of_fg hT ?_,
      fun hk => absurd ((le_max_right _ _).trans hk) (Nat.not_succ_le_zero _)⟩
    rintro _ ⟨x, rfl⟩
    rw [hc, LinearMap.comp_apply]
    obtain ⟨a, b, hab⟩ := sq'.exists_incl_sub_incl_eq (ModuleCat.of ℤ (ULift.{u} ℤ))
      (integralIncl (union_subset_union h₁ h₂) 0 x)
    rw [← hab]
    exact hmem a b
  | succ j =>
    have hnat : ∀ x, sq'.bd (ModuleCat.of ℤ (ULift.{u} ℤ)) j
        (integralIncl (union_subset_union h₁ h₂) (j + 1) x) =
        integralIncl (inter_subset_inter h₁ h₂) j (sq.bd (ModuleCat.of ℤ (ULift.{u} ℤ)) j x) :=
      fun x => sq.bd_map (ModuleCat.of ℤ (ULift.{u} ℤ)) sq' (ContinuousMap.id M) h₁ h₂ j x
    refine ⟨?_, fun hk => ?_⟩
    · rw [hc, LinearMap.range_comp]
      refine fg_map_of_chase _ (sq'.bd (ModuleCat.of ℤ (ULift.{u} ℤ)) j) _ _
        (fg_of_le_of_fg (f₁₂ j).1 ?_) hT fun b _ hb => ?_
      · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨_, (hnat x).symm⟩
      · obtain ⟨a, b, rfl⟩ := (sq'.bd_eq_zero_iff (ModuleCat.of ℤ (ULift.{u} ℤ)) j b).1 hb
        exact hmem a b
    · have hn₁ : n₁ ≤ j + 1 := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
      have hn₂ : n₂ ≤ j + 1 := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
      have hn₁₂ : n₁₂ ≤ j := Nat.le_of_succ_le_succ ((le_max_right _ _).trans hk)
      refine LinearMap.ext fun x => ?_
      rw [hc, LinearMap.comp_apply, LinearMap.zero_apply]
      obtain ⟨a, b, hab⟩ := (sq'.bd_eq_zero_iff (ModuleCat.of ℤ (ULift.{u} ℤ)) j _).1
        ((hnat x).trans (by rw [(f₁₂ j).2 hn₁₂, LinearMap.zero_apply]))
      rw [← hab, hdiff, (f₁ (j + 1)).2 hn₁, (f₂ (j + 1)).2 hn₂, LinearMap.zero_apply,
        LinearMap.zero_apply, sub_zero]

/-- Two compact sets with open neighbourhoods `V'₁` and `V'₂`, in a Hausdorff space, have
smaller open neighbourhoods whose intersection lies in a given open set that contains the
intersection of the two compact sets. -/
theorem exists_isOpen_inter_subset [T2Space M] {K₁ K₂ V'₁ V'₂ O : Set M} (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) (hV'₁ : IsOpen V'₁) (hV'₂ : IsOpen V'₂) (hO : IsOpen O) (h₁ : K₁ ⊆ V'₁)
    (h₂ : K₂ ⊆ V'₂) (hKO : K₁ ∩ K₂ ⊆ O) :
    ∃ V₁ V₂, IsOpen V₁ ∧ IsOpen V₂ ∧ K₁ ⊆ V₁ ∧ K₂ ⊆ V₂ ∧ V₁ ⊆ V'₁ ∧ V₂ ⊆ V'₂ ∧
      V₁ ∩ V₂ ⊆ O := by
  obtain ⟨W₁, W₂, hW₁, hW₂, hsub₁, hsub₂, hW⟩ := SeparatedNhds.of_isCompact_isCompact
    (hK₁.diff hO) (hK₂.diff hO)
    (Set.disjoint_left.2 fun x hx₁ hx₂ => hx₁.2 (hKO ⟨hx₁.1, hx₂.1⟩))
  refine ⟨V'₁ ∩ (W₁ ∪ O), V'₂ ∩ (W₂ ∪ O), hV'₁.inter (hW₁.union hO),
    hV'₂.inter (hW₂.union hO), fun x hx => ⟨h₁ hx, ?_⟩, fun x hx => ⟨h₂ hx, ?_⟩,
    inter_subset_left, inter_subset_left, ?_⟩
  · exact (em (x ∈ O)).elim Or.inr fun hxO => Or.inl (hsub₁ ⟨hx, hxO⟩)
  · exact (em (x ∈ O)).elim Or.inr fun hxO => Or.inl (hsub₂ ⟨hx, hxO⟩)
  · rintro x ⟨⟨-, hx₁ | hx₁⟩, -, hx₂ | hx₂⟩
    · exact absurd hx₂ (Set.disjoint_left.1 hW hx₁)
    all_goals assumption

/-- The union of two compact image finite sets of a Hausdorff space is image finite when their
intersection is image finite. -/
theorem IsImageFinite.union [T2Space M] {K₁ K₂ : Set M} (hK₁ : IsCompact K₁)
    (hK₂ : IsCompact K₂) (h₁ : IsImageFinite K₁) (h₂ : IsImageFinite K₂)
    (h₁₂ : IsImageFinite (K₁ ∩ K₂)) : IsImageFinite (K₁ ∪ K₂) := by
  intro U hU hKU
  obtain ⟨V'₁, hV'₁, hKV'₁, hU₁, n₁, f₁⟩ := h₁ U hU (subset_union_left.trans hKU)
  obtain ⟨V'₂, hV'₂, hKV'₂, hU₂, n₂, f₂⟩ := h₂ U hU (subset_union_right.trans hKU)
  obtain ⟨W, hW, hKW, hWV', n₁₂, f₁₂⟩ :=
    h₁₂ (V'₁ ∩ V'₂) (hV'₁.inter hV'₂) (inter_subset_inter hKV'₁ hKV'₂)
  obtain ⟨V₁, V₂, hV₁, hV₂, hKV₁, hKV₂, hV₁V'₁, hV₂V'₂, hV₁₂⟩ :=
    exists_isOpen_inter_subset hK₁ hK₂ hV'₁ hV'₂ hW hKV'₁ hKV'₂ hKW
  exact ⟨V₁ ∪ V₂, hV₁.union hV₂, union_subset_union hKV₁ hKV₂, _, _,
    HasFiniteImage.union hV₁ hV₂ hV'₁ hV'₂ hV₁V'₁ hV₂V'₂ hU₁ hU₂ f₁ f₂ (f₁₂.comp_left hV₁₂)⟩

end Union

end SingularHomology
