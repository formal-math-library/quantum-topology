import Canon.Lemmas.ComplementaryLemmas.TwistedRealization
import Canon.NumberTheory.Motive.Realization
import Canon.NumberTheory.ClassFieldTheory.WeilGroup
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.RepresentationTheory.Homological.ContCohomology.LowDegree

open CategoryTheory Limits MonoidalCategory TensorProduct

noncomputable section

universe u

namespace FilteredVectCat

variable (K : Type u) [Field K]

/-- A filtration is trivial iff `Fil^i = Δ` for `i ≤ 0` and `Fil^i = 0` for `i > 0`. -/
theorem isTrivial_iff (D : FilteredVectCat K) :
    D.IsTrivial ↔ ∀ i, D.fil i = if i ≤ 0 then ⊤ else ⊥ := by
  refine ⟨fun h i => ?_, fun h => ⟨by rw [h 0, if_pos le_rfl], by rw [h 1, if_neg (by omega)]⟩⟩
  split_ifs with hi
  · exact eq_top_iff.2 (h.1 ▸ D.antitone hi)
  · exact eq_bot_iff.2 (h.2 ▸ D.antitone (by omega : (1 : ℤ) ≤ i))

end FilteredVectCat

namespace FDFilteredVectCat

variable (K : Type u) [Field K]

/-- `K(n)`: `K` with `Fil^i = K` for `i ≤ -n` and `Fil^i = 0` for `i > -n` (`H_dR(ℚ(n))`). -/
def tate (n : ℤ) : FDFilteredVectCat K where
  obj :=
    { carrier := K
      fil i := if i ≤ -n then ⊤ else ⊥
      antitone i j h := by
        dsimp only
        split_ifs with h₁ h₂ <;> first | exact le_rfl | exact bot_le | exact absurd (h.trans h₁) h₂
      exhaustive := eq_top_iff.2 (le_iSup_of_le (-n) (if_pos le_rfl).ge)
      separated := eq_bot_iff.2 (iInf_le_of_le (-n + 1) (if_neg (by omega)).le) }
  property := Module.Finite.self K

theorem tate_fil (n i : ℤ) : (tate K n).obj.fil i = if i ≤ -n then ⊤ else ⊥ := rfl

theorem unit_fil (i : ℤ) :
    (FDFilteredVectCat.unit K).obj.fil i = if i ≤ 0 then ⊤ else ⊥ := rfl

variable {K} in
/-- An isomorphism in `Fil_K` from a linear equivalence carrying `Fil^i` onto `Fil^i`. -/
def filIso {D E : FDFilteredVectCat K} (e : D.obj ≃ₗ[K] E.obj)
    (h : ∀ i, (D.obj.fil i).map e.toLinearMap = E.obj.fil i) : D ≅ E :=
  ObjectProperty.isoMk _
    { hom := ⟨e.toLinearMap, fun i => (h i).le⟩
      inv := ⟨e.symm.toLinearMap, fun i x hx => by
        obtain ⟨y, hy, rfl⟩ := hx
        rw [← h i] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        simpa using hz⟩
      hom_inv_id := FilteredVectCat.Hom.ext (LinearMap.ext fun x => e.symm_apply_apply x)
      inv_hom_id := FilteredVectCat.Hom.ext (LinearMap.ext fun x => e.apply_symm_apply x) }

variable {K} in
/-- An isomorphism in `Fil_F` gives a `K`-linear equivalence of the underlying spaces. -/
def carrierEquiv {D E : FDFilteredVectCat K} (e : D ≅ E) : D.obj.carrier ≃ₗ[K] E.obj.carrier :=
  LinearEquiv.ofLinearMap e.hom.hom.hom e.inv.hom.hom
    (LinearMap.ext fun x => congrArg (fun φ : E ⟶ E => φ.hom.hom x) e.inv_hom_id)
    (LinearMap.ext fun x => congrArg (fun φ : D ⟶ D => φ.hom.hom x) e.hom_inv_id)

/-- `K(m + n) ≅ K(m) ⊗ K(n)` in `Fil_K`, by `K ≅ K ⊗_K K`. -/
def tateTensorIso (m n : ℤ) : tate K (m + n) ≅ FDFilteredVectCat.tensor (tate K m) (tate K n) :=
  filIso (TensorProduct.lid K K).symm fun i => by
    change Submodule.map ((TensorProduct.lid K K).symm : K →ₗ[K] K ⊗[K] K)
        (if i ≤ -(m + n) then ⊤ else ⊥) = ⨆ a : ℤ, Submodule.map₂ (TensorProduct.mk K K K)
          (if a ≤ -m then (⊤ : Submodule K K) else ⊥) (if i - a ≤ -n then ⊤ else ⊥)
    by_cases hi : i ≤ -(m + n)
    · rw [if_pos hi, Submodule.map_top, LinearEquiv.range]
      refine (eq_top_iff.2 (le_iSup_of_le (-m) ?_)).symm
      rw [if_pos le_rfl, if_pos (by omega), map₂_mk_top_top_eq_top]
    · rw [if_neg hi, Submodule.map_bot]
      refine (eq_bot_iff.2 (iSup_le fun a => ?_)).symm
      by_cases ha : a ≤ -m
      · rw [if_neg (by omega : ¬ i - a ≤ -n), Submodule.map₂_bot_right]
      · rw [if_neg ha, Submodule.map₂_bot_left]

/-- `gr^0 K[0] = K`: the unit object has one-dimensional graded piece in degree `0`. -/
theorem finrank_gr_unit_zero : Module.finrank K ((FDFilteredVectCat.unit K).obj.gr 0) = 1 := by
  have hp : ((FDFilteredVectCat.unit K).obj.fil (0 + 1)).comap
      ((FDFilteredVectCat.unit K).obj.fil 0).subtype = ⊥ := by
    rw [unit_fil K (0 + 1), if_neg (by omega), Submodule.comap_bot, Submodule.ker_subtype]
  rw [(Submodule.quotEquivOfEqBot _ hp).finrank_eq, unit_fil K 0, if_pos le_rfl, finrank_top]
  exact Module.finrank_self K

/-- `gr^{-1} K[0] = 0`. -/
theorem finrank_gr_unit_neg_one :
    Module.finrank K ((FDFilteredVectCat.unit K).obj.gr (-1)) = 0 := by
  have hp : ((FDFilteredVectCat.unit K).obj.fil (-1 + 1)).comap
      ((FDFilteredVectCat.unit K).obj.fil (-1)).subtype = ⊤ := by
    rw [unit_fil K (-1 + 1), if_pos (by omega), Submodule.comap_top]
  have : Subsingleton ((FDFilteredVectCat.unit K).obj.gr (-1)) :=
    Submodule.Quotient.subsingleton_iff.2 hp
  exact Module.finrank_zero_of_subsingleton

/-- On `Fil_F`, `gr^i` is the `i`-th component of the associated graded functor. -/
theorem gr_eq_fdGr (D : FDFilteredVectCat K) (i : ℤ) :
    (FDFilteredVectCat.gr.obj D).obj i = ModuleCat.of K (D.obj.gr i) := rfl

/-- `K(n)` has the trivial filtration iff `n = 0`. -/
theorem isTrivial_tate_iff (n : ℤ) : (tate K n).obj.IsTrivial ↔ n = 0 := by
  constructor
  · rintro ⟨h0, h1⟩
    have h0 : (if (0 : ℤ) ≤ -n then ⊤ else ⊥ : Submodule K K) = ⊤ := h0
    have h1 : (if (1 : ℤ) ≤ -n then ⊤ else ⊥ : Submodule K K) = ⊥ := h1
    have a : 0 ≤ -n := by
      by_contra h
      rw [if_neg h] at h0
      exact bot_ne_top h0
    have b : ¬ 1 ≤ -n := fun h => by
      rw [if_pos h] at h1
      exact top_ne_bot h1
    omega
  · rintro rfl
    exact ⟨by rw [tate_fil, if_pos (by omega)], by rw [tate_fil, if_neg (by omega)]⟩

/-- The unit object `K[0]` of `Fil_K` has the trivial filtration. -/
theorem isTrivial_unit : (FDFilteredVectCat.unit K).obj.IsTrivial :=
  (FilteredVectCat.isTrivial_iff K _).2 (unit_fil K)

variable {K} in
/-- Triviality of the filtration is invariant under isomorphism in `Fil_F`. -/
theorem isTrivial_of_iso {D E : FDFilteredVectCat K} (e : D ≅ E) (hE : E.obj.IsTrivial) :
    D.obj.IsTrivial := by
  have gf : ∀ x, e.inv.hom.hom (e.hom.hom.hom x) = x :=
    fun x => congrArg (fun φ : D ⟶ D => φ.hom.hom x) e.hom_inv_id
  refine ⟨eq_top_iff.2 fun x _ => ?_, eq_bot_iff.2 fun x hx => ?_⟩
  · rw [← gf x]
    exact e.inv.hom.map_fil 0 (Submodule.mem_map_of_mem (hE.1 ▸ Submodule.mem_top))
  · have := e.hom.hom.map_fil 1 (Submodule.mem_map_of_mem hx)
    rw [hE.2, Submodule.mem_bot] at this
    rw [Submodule.mem_bot, ← gf x, this, map_zero]

end FDFilteredVectCat

namespace ContinuousCohomology

/-- The trivial action of a topological group on `ℤ`, as an object of `TopRep ℤ G`. -/
abbrev trivialTopRep (G : Type) [Group G] [TopologicalSpace G] : TopRep ℤ G :=
  TopRep.of (ContRepresentation.trivial ℤ G ℤ)

/-- The invariants of the trivial representation on `ℤ` are all of `ℤ`. -/
def trivialInvariantsEquiv (G : Type) [Group G] [TopologicalSpace G] :
    (ContRepresentation.trivial ℤ G ℤ).invariants ≃L[ℤ] ℤ where
  toFun := Subtype.val
  invFun v := ⟨v, fun _ => rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- `H^0(G, ℤ) = ℤ` for the trivial action: degree-zero continuous cohomology is the invariants
(the agreement theorem for `continuousCohomology` as `H^*(W_E, -)`). -/
theorem zero_trivial_int (G : Type) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    Nonempty (continuousCohomology 0 (trivialTopRep G) ≅ TopModuleCat.of ℤ ℤ) :=
  ⟨ContinuousCohomology.zeroIso _ ≪≫ TopModuleCat.ofIso (trivialInvariantsEquiv G)⟩

section WeilGroup

open IsNonarchimedeanLocalField

variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  (Es : Type) [Field Es] [Algebra E Es] [IsSepClosure E Es]

/-- `H^0(W_E, A) ≅ A^{W_E}`: degree-zero Weil cohomology of `E` is the `W_E`-invariants. -/
theorem zero_weilGroup_iso_invariants (k : Type) [Ring k] [TopologicalSpace k]
    (A : TopRep k (WeilGroup E Es)) :
    Nonempty (continuousCohomology 0 A ≅ TopModuleCat.of k A.ρ.invariants) :=
  ⟨ContinuousCohomology.zeroIso A⟩

/-- `H^0(W_E, ℚ(χ)) = 0` for a character `χ` of `W_E` taking the value `-1`: the invariants of a
non-trivial sign character vanish. -/
theorem zero_weilGroup_sign (χ : WeilGroup E Es →* (ℚ →L[ℚ] ℚ)) (σ : WeilGroup E Es)
    (hσ : χ σ = -ContinuousLinearMap.id ℚ ℚ) :
    Nonempty (continuousCohomology 0 (TopRep.of (ContRepresentation.ofMonoidHom χ)) ≅
      TopModuleCat.of ℚ (⊥ : Submodule ℚ ℚ)) := by
  have h : (ContRepresentation.ofMonoidHom χ).invariants = ⊥ := by
    refine eq_bot_iff.2 fun x hx => ?_
    have h1 : χ σ x = x := hx σ
    rw [hσ] at h1
    have h2 : -x = x := h1
    rw [Submodule.mem_bot]
    linarith
  obtain ⟨e⟩ := zero_weilGroup_iso_invariants E Es ℚ (TopRep.of (ContRepresentation.ofMonoidHom χ))
  exact ⟨e ≪≫ eqToIso (by rw [TopRep.of_ρ, h])⟩

end WeilGroup

end ContinuousCohomology

namespace DeRhamRealization

variable (K : Type u) [Field K]

/-- The functor `n ↦ K(n)` on the discrete category of the integers. -/
abbrev tateFunctor : Discrete (Multiplicative ℤ) ⥤ FDFilteredVectCat K :=
  Discrete.functor fun n => FDFilteredVectCat.tate K (Multiplicative.toAdd n)

theorem tateFunctor_map_apply {M N : Discrete (Multiplicative ℤ)} (f : M ⟶ N) (x : K) :
    ((tateFunctor K).map f).hom.hom x = x := by
  obtain ⟨m⟩ := M
  obtain ⟨n⟩ := N
  obtain rfl : m = n := Discrete.eq_of_hom f
  rfl

variable {K} {Mot : Type*} [Category Mot] [MonoidalCategory Mot] [BraidedCategory Mot]

variable (K)

end DeRhamRealization

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {W : Type u} [Group W]

variable (k) in
/-- The empty `k`-scheme. -/
def emptyBase : Over (Spec (.of k)) := Over.mk (isInitialOfIsEmpty.to _ : (∅ : Scheme.{u}) ⟶ _)

instance isEmpty_emptyBase : IsEmpty ↥(emptyBase k).left :=
  inferInstanceAs (IsEmpty ↥(∅ : Scheme.{u}))

instance isEmpty_pullback_emptyBase (X : Over (Spec (.of k))) :
    IsEmpty ↥(pullback X.hom (emptyBase k).hom) :=
  ⟨fun x => isEmptyElim ((pullback.snd X.hom (emptyBase k).hom) x)⟩

theorem isEmpty_of_hom {Y Z : Scheme.{u}} [IsEmpty Z] (f : Y ⟶ Z) : IsEmpty Y :=
  ⟨fun y => isEmptyElim (f y)⟩

variable (X) in
/-- `X × ∅` is initial. -/
def emptyInitial : IsInitial (pullback X.hom (emptyBase k).hom) := isInitialOfIsEmpty

variable (X W) in
/-- The Hurwitz cover over the empty base: `X̃ = X × ∅ = ∅`, `π = 𝟙`. -/
def HurwitzCover.emptyCover : HurwitzCover X W (emptyBase k) where
  cover := pullback X.hom (emptyBase k).hom
  π := 𝟙 _
  act := 1
  proper := inferInstance
  smooth := ⟨fun x => isEmptyElim x⟩
  finite := inferInstance
  flat := inferInstance
  torsor := by
    refine ⟨⊤, by simp, fun y _ => isEmptyElim y, ⟨fun y => isEmptyElim y.1⟩, ?_⟩
    have : IsEmpty ↥(pullback (𝟙 (pullback X.hom (emptyBase k).hom)) (𝟙 _)) :=
      isEmpty_of_hom (pullback.fst _ _)
    exact @isIso_of_isEmpty _ _ _ (isEmpty_of_hom (Scheme.Opens.ι _))

/-- `π` is surjective: it is closed (finite) and its image contains the torsor locus, which is
dense in every fibre over `S`. -/
theorem HurwitzCover.surjective_π {S : Over (Spec (.of k))} (c : HurwitzCover X W S) :
    Function.Surjective c.π := by
  obtain ⟨U, hU, -, hπU, -⟩ := c.torsor
  have := c.finite
  have hcl : IsClosed (Set.range c.π) := c.π.isClosedMap.isClosed_range
  have hsub : SetLike.coe U ⊆ Set.range c.π := fun y hy => by
    obtain ⟨x, hx⟩ := (c.π ∣_ U).surjective ⟨y, hy⟩
    exact ⟨x.1, by rw [← morphismRestrict_base_coe, hx]⟩
  intro y
  have hy : (⟨y, rfl⟩ : (pullback.snd X.hom S.hom ⁻¹' {pullback.snd X.hom S.hom y} :
      Set ↥(pullback X.hom S.hom))) ∈ closure {z | z.1 ∈ SetLike.coe U} := by
    rw [(hU _).closure_eq]
    exact Set.mem_univ _
  exact hcl.closure_subset_iff.2 hsub (map_mem_closure continuous_subtype_val hy fun _ hz => hz)

/-- `H(∅)` is a single point, as for the functor of points of any scheme. -/
theorem HurwitzCover.classes_emptyBase_unique :
    Nonempty (HurwitzCover.classes X W (emptyBase k)) ∧
      Subsingleton (HurwitzCover.classes X W (emptyBase k)) := by
  refine ⟨⟨Quot.mk _ (emptyCover X W)⟩, ⟨?_⟩⟩
  rintro ⟨c⟩ ⟨c'⟩
  apply Quot.sound
  have := isEmpty_of_hom c.π
  have := isEmpty_of_hom c'.π
  let h := isInitialOfIsEmpty (X := c.cover)
  exact ⟨h.uniqueUpToIso isInitialOfIsEmpty, h.hom_ext _ _, fun _ => h.hom_ext _ _⟩

/-- Two Hurwitz covers have the same class in `H(S)` iff they are `W`-equivariantly isomorphic over
`X × S`: the relation defining `HurwitzCover.classes` is already an equivalence. -/
theorem HurwitzCover.classes_mk_eq_iff {S : Over (Spec (.of k))} {c c' : HurwitzCover X W S} :
    (Quot.mk _ c : HurwitzCover.classes X W S) = Quot.mk _ c' ↔
      ∃ e : c.cover ≅ c'.cover, e.hom ≫ c'.π = c.π ∧
        ∀ w, (c.act w).hom.left ≫ e.hom = e.hom ≫ (c'.act w).hom.left := by
  refine ⟨fun h => (Equivalence.eqvGen_iff ⟨fun a => ?_, fun {a b} hab => ?_,
    fun {a b d} hab hbd => ?_⟩).1 (Quot.eqvGen_exact h), fun h => Quot.sound h⟩
  · exact ⟨Iso.refl _, Category.id_comp _, fun _ => by simp⟩
  · obtain ⟨e, hπ, hw⟩ := hab
    refine ⟨e.symm, by rw [Iso.symm_hom, Iso.inv_comp_eq, hπ], fun w => ?_⟩
    rw [Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← hw, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  · obtain ⟨e, hπ, hw⟩ := hab
    obtain ⟨e', hπ', hw'⟩ := hbd
    refine ⟨e ≪≫ e', by rw [Iso.trans_hom, Category.assoc, hπ', hπ], fun w => ?_⟩
    rw [Iso.trans_hom, ← Category.assoc, hw, Category.assoc, hw', Category.assoc]

variable {tD : Over X.left} {actT : W →* Aut tD} {tRS : tD.left.Opens}

/-- If `t_D → X` is a monomorphism, forgetting `γ` (the map `h : B' → H`) is injective on
`S`-points: two points of `B'` with the same underlying Hurwitz cover are equal. -/
theorem HurwitzCover.WithMap.ext_of_mono [Mono tD.hom] {S : Over (Spec (.of k))}
    {c c' : HurwitzCover.WithMap tD actT tRS S} (h : c.toHurwitzCover = c'.toHurwitzCover) :
    c = c' := by
  obtain ⟨c₀, γ, hS, hX, he, hd⟩ := c
  obtain ⟨c₀', γ', hS', hX', he', hd'⟩ := c'
  dsimp only at h
  subst h
  obtain rfl : γ = γ' := by
    apply pullback.hom_ext
    · rw [← cancel_mono tD.hom, Category.assoc, Category.assoc, hX, hX']
    · rw [hS, hS']
  rfl

variable (tD actT tRS) in
/-- The point of `B'` over the empty base. -/
def HurwitzCover.WithMap.emptyWithMap : HurwitzCover.WithMap tD actT tRS (emptyBase k) where
  toHurwitzCover := HurwitzCover.emptyCover X W
  γ := (emptyInitial X).to _
  over_S := (emptyInitial X).hom_ext _ _
  over_X := (emptyInitial X).hom_ext _ _
  equivariant _ := (emptyInitial X).hom_ext _ _
  dense_rs s := isEmptyElim s

/-- `B'(∅)` is a single point. -/
theorem HurwitzCover.WithMap.classes_emptyBase_unique :
    Nonempty (HurwitzCover.WithMap.classes tD actT tRS (emptyBase k)) ∧
      Subsingleton (HurwitzCover.WithMap.classes tD actT tRS (emptyBase k)) := by
  refine ⟨⟨Quot.mk _ (emptyWithMap tD actT tRS)⟩, ⟨?_⟩⟩
  rintro ⟨c⟩ ⟨c'⟩
  apply Quot.sound
  have := isEmpty_of_hom c.π
  have := isEmpty_of_hom c'.π
  let h := isInitialOfIsEmpty (X := c.cover)
  exact ⟨h.uniqueUpToIso isInitialOfIsEmpty, h.hom_ext _ _, h.hom_ext _ _, fun _ => h.hom_ext _ _⟩

/-- `h_S` is `Quot.map` of the forgetful map `toHurwitzCover`. -/
theorem HurwitzCover.WithMap.classesMap_eq_quot_map (S : Over (Spec (.of k))) :
    HurwitzCover.WithMap.classesMap (tD := tD) (actT := actT) (tRS := tRS) S =
      Quot.map HurwitzCover.WithMap.toHurwitzCover fun _ _ ⟨e, hπ, _, hw⟩ => ⟨e, hπ, hw⟩ :=
  rfl

variable (tD actT tRS) in
/-- Over the empty base, `h_∅` sends the point of `B'(∅)` to the point of `H(∅)`, the class of the
empty cover. -/
theorem HurwitzCover.WithMap.classesMap_emptyWithMap :
    HurwitzCover.WithMap.classesMap (emptyBase k) (Quot.mk _ (emptyWithMap tD actT tRS)) =
      Quot.mk _ (HurwitzCover.emptyCover X W) := by
  rw [classesMap_eq_quot_map]
  rfl

/-- If `t_D → X` is a monomorphism, `h_S : B'(S) → H(S)` is injective: a `W`-equivariant
isomorphism of covers over `X × S` automatically respects the maps `γ`. -/
theorem HurwitzCover.WithMap.classesMap_injective [Mono tD.hom] (S : Over (Spec (.of k))) :
    Function.Injective
      (HurwitzCover.WithMap.classesMap (tD := tD) (actT := actT) (tRS := tRS) S) := by
  rintro ⟨c⟩ ⟨c'⟩ h
  rw [classesMap_eq_quot_map] at h
  obtain ⟨e, hπ, hw⟩ := HurwitzCover.classes_mk_eq_iff.1 h
  refine Quot.sound ⟨e, hπ, ?_, hw⟩
  apply pullback.hom_ext
  · rw [← cancel_mono tD.hom, Category.assoc, Category.assoc, Category.assoc, c'.over_X,
      c.over_X, ← Category.assoc, hπ]
  · rw [Category.assoc, c'.over_S, ← Category.assoc, hπ, c.over_S]

end AlgebraicGeometry
