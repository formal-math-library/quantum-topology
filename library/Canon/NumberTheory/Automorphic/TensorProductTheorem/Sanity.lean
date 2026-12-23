import Canon.NumberTheory.Automorphic.TensorProductTheorem
import Mathlib.Topology.Algebra.Constructions

open Filter RestrictedProduct
open scoped RestrictedProduct

namespace Representation.LocalComponentSanity

/-- Every complex representation on the line `ℂ` is irreducible. -/
theorem isIrreducible_complex {H : Type*} [Monoid H] (χ : Representation ℂ H ℂ) :
    χ.IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h => by
    have h1 : (1 : ℂ) ∈ ((⊤ : Subrepresentation χ).toSubmodule) := Submodule.mem_top
    rw [← h] at h1
    exact one_ne_zero ((Submodule.mem_bot ℂ).1 h1)⟩
  eq_bot_or_eq_top s := (eq_bot_or_eq_top s.toSubmodule).imp
    (fun hs => Subrepresentation.toSubmodule_injective hs)
    (fun hs => Subrepresentation.toSubmodule_injective hs)

/-- A representation on the zero space is not irreducible. -/
theorem not_isIrreducible_punit {H : Type*} [Monoid H] (χ : Representation ℂ H PUnit) :
    ¬ χ.IsIrreducible := fun h => by
  obtain ⟨a, b, hab⟩ := h.toNontrivial.exists_pair_ne
  have : Subsingleton (Submodule ℂ PUnit) := (Submodule.subsingleton_iff ℂ).2 inferInstance
  exact hab (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))

/-- A group in which `{1}` is open is in Casselman's regime. -/
theorem compactOpenBasis_of_isOpen_one {H : Type*} [Group H] [TopologicalSpace H]
    (h : IsOpen ({1} : Set H)) : Subgroup.CompactOpenBasis H := by
  unfold Subgroup.CompactOpenBasis
  rw [(isOpen_singleton_iff_nhds_eq_pure 1).1 h]
  exact ⟨fun s => ⟨fun hs => ⟨⊥, ⟨by simpa only [Subgroup.coe_bot] using h,
      by simpa only [Subgroup.coe_bot] using isCompact_singleton⟩,
      by simpa only [Subgroup.coe_bot, Set.singleton_subset_iff] using Filter.mem_pure.1 hs⟩,
    fun ⟨K, _, hK⟩ => Filter.mem_pure.2 (hK K.one_mem)⟩⟩

/-- Every complex representation on `ℂ` of a group in which `{1}` is open is admissible. -/
theorem isAdmissible_complex {H : Type*} [Group H] [TopologicalSpace H]
    (h : IsOpen ({1} : Set H)) (χ : Representation ℂ H ℂ) : χ.IsAdmissible :=
  ⟨⟨compactOpenBasis_of_isOpen_one h, fun _ => ⟨⊥, by simpa only [Subgroup.coe_bot] using h,
    fun k hk => by rw [Subgroup.mem_bot.1 hk, map_one, Module.End.one_apply]⟩⟩,
    fun _ _ _ => inferInstance⟩

/-- The restricted product of one copy of `ℤˣ` with respect to `ℤˣ` itself. -/
abbrev GU : Type := Πʳ _ : Unit, [ℤˣ, (⊤ : Subgroup ℤˣ)]

/-- `{1}` is open in the one-place restricted product. -/
theorem isOpen_one_GU : IsOpen ({1} : Set GU) := by
  have := (isOpenEmbedding_structureMap (R := fun _ : Unit => ℤˣ)
    (A := fun _ => ((⊤ : Subgroup ℤˣ) : Set ℤˣ)) fun _ => isOpen_discrete _).isOpenMap
    {1} (isOpen_discrete _)
  rw [Set.image_singleton] at this
  convert this using 2
  exact RestrictedProduct.ext _ _ fun _ => rfl

/-- The sign character `u ↦ u` of `ℤˣ` on `ℂ`. -/
def signRep : Representation ℂ ℤˣ ℂ where
  toFun u := ((u : ℤ) : ℂ) • LinearMap.id
  map_one' := by
    ext
    simp only [Units.val_one, Int.cast_one, one_smul, LinearMap.id_coe, id_eq,
      Module.End.one_apply]
  map_mul' a b := by
    ext
    simp only [Units.val_mul, Int.cast_mul, LinearMap.smul_apply, LinearMap.id_coe, id_eq,
      smul_eq_mul, mul_one, Module.End.mul_apply]

/-- The sign character sends `-1` to `-1`. -/
theorem signRep_neg_one (w : ℂ) : signRep (-1) w = -w := by
  simp only [signRep, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_neg, Units.val_one, Int.reduceNeg,
    Int.cast_neg, Int.cast_one, neg_smul, one_smul, LinearMap.neg_apply, LinearMap.id_coe, id_eq]

/-- The evaluation `GU → ℤˣ` at the one place. -/
abbrev evalU : GU →* ℤˣ := evalMonoidHom (fun _ : Unit => ℤˣ) ()

/-- At one place, `⊗ x_v ↦ x_()`: the coordinate of a restricted tuple. -/
def evalUnit {W : Unit → Type} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)] (e : ∀ v, W v) :
    RestrictedMultilinearMap ℂ e (W ()) :=
  ⟨fun y => y.1 (), fun _ _ _ μ _ _ _ hμ => by cases μ; exact hμ⟩

/-- The restricted tuple `(1)` at one place. -/
def oneTuple : RestrictedTensorProduct.Tuple (fun _ : Unit => (1 : ℂ)) :=
  ⟨fun _ => 1, Eventually.of_forall fun _ => rfl⟩

/-- At one place, `⊗'_{1} ℂ ≃ ℂ`. -/
noncomputable def equivU :
    RestrictedTensorProduct ℂ (fun _ : Unit => ℂ) (fun _ => (1 : ℂ)) ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofLinearMap (RestrictedTensorProduct.lift (evalUnit _))
    (LinearMap.toSpanSingleton ℂ _ (RestrictedTensorProduct.tprod ℂ _ oneTuple))
    (LinearMap.ext_ring (by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.toSpanSingleton_apply,
        one_smul, RestrictedTensorProduct.lift_tprod, evalUnit, RestrictedMultilinearMap.coe_mk,
        oneTuple, LinearMap.id_coe, id_eq]))
    (Submodule.linearMap_qext _ <| Finsupp.lhom_ext' fun x => LinearMap.ext_ring <| by
      change LinearMap.toSpanSingleton ℂ _ (RestrictedTensorProduct.tprod ℂ _ oneTuple)
        (RestrictedTensorProduct.lift (evalUnit _) (RestrictedTensorProduct.tprod ℂ _ x)) =
          RestrictedTensorProduct.tprod ℂ _ x
      rw [RestrictedTensorProduct.lift_tprod, LinearMap.toSpanSingleton_apply,
        (RestrictedTensorProduct.tprod ℂ _).map_relation x oneTuple oneTuple () (x.1 ()) 0
          (fun i hi => (hi (Subsingleton.elim _ _)).elim)
          (by simp only [oneTuple, smul_eq_mul, mul_one, add_zero]),
        zero_smul, add_zero]
      rfl)

/-- `w ↦ ∏_v w_v` on restricted tuples of lines `ℂ` with `e_v = 1`. -/
noncomputable def lineProd (ι : Type*) : RestrictedMultilinearMap ℂ (fun _ : ι => (1 : ℂ)) ℂ where
  toFun w := ∏ᶠ x, w.1 x
  map_relation' w w₁ w₂ μ a b hagree hμ := by
    have hsplit : ∀ w : RestrictedTensorProduct.Tuple (fun _ : ι => (1 : ℂ)),
        ∏ᶠ x, w.1 x = w.1 μ * ∏ᶠ (x) (_ : x ≠ μ), w.1 x := fun w =>
      (mul_finprod_cond_ne μ (eventually_cofinite.1 w.2)).symm
    have h1 : ∏ᶠ (x) (_ : x ≠ μ), w.1 x = ∏ᶠ (x) (_ : x ≠ μ), w₁.1 x :=
      finprod_congr fun x => finprod_congr fun hx => (hagree x hx).1
    have h2 : ∏ᶠ (x) (_ : x ≠ μ), w₂.1 x = ∏ᶠ (x) (_ : x ≠ μ), w₁.1 x :=
      finprod_congr fun x => finprod_congr fun hx => (hagree x hx).2.symm.trans (hagree x hx).1
    rw [hsplit w, hsplit w₁, hsplit w₂, hμ, h1, h2]
    simp only [smul_eq_mul, add_mul, mul_assoc]

/-- The restricted tuple `(1)_v`. -/
def onesTuple (ι : Type*) : RestrictedTensorProduct.Tuple (fun _ : ι => (1 : ℂ)) :=
  ⟨fun _ => 1, Eventually.of_forall fun _ => rfl⟩

/-- In `⊗'_v ℂ`, `⊗_v w_v = (∏_v w_v) • ⊗_v 1`, for tuples equal to `1` off a finite set. -/
theorem tprod_eq_smul_of_finset (ι : Type*) :
    ∀ (S : Finset ι) (w : RestrictedTensorProduct.Tuple (fun _ : ι => (1 : ℂ))),
      (∀ x ∉ S, w.1 x = 1) → RestrictedTensorProduct.tprod ℂ _ w =
        (∏ᶠ x, w.1 x) • RestrictedTensorProduct.tprod ℂ _ (onesTuple ι) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro w hw
    have : w = onesTuple ι := Subtype.ext (funext fun x => hw x (Finset.notMem_empty x))
    subst this
    rw [show ∏ᶠ x, (onesTuple ι).1 x = 1 from finprod_one, one_smul]
  | insert μ S _ ih =>
    intro w hw
    have hsplit : ∀ w : RestrictedTensorProduct.Tuple (fun _ : ι => (1 : ℂ)),
        ∏ᶠ x, w.1 x = w.1 μ * ∏ᶠ (x) (_ : x ≠ μ), w.1 x := fun w =>
      (mul_finprod_cond_ne μ (eventually_cofinite.1 w.2)).symm
    let w₁ : RestrictedTensorProduct.Tuple (fun _ : ι => (1 : ℂ)) :=
      ⟨Function.update w.1 μ 1, by
        filter_upwards [w.2, eventually_cofinite_ne μ] with x hx hxμ
        rw [Function.update_of_ne hxμ, hx]⟩
    have hw₁def : ∀ x, w₁.1 x = Function.update w.1 μ 1 x := fun _ => rfl
    have hw₁ : ∀ x ∉ S, w₁.1 x = 1 := fun x hx => by
      by_cases h : x = μ
      · subst h; rw [hw₁def]; exact Function.update_self _ _ _
      · rw [hw₁def, Function.update_of_ne h]
        exact hw x (by simp only [Finset.mem_insert, h, hx, or_self, not_false_eq_true])
    have hagree : ∀ x, x ≠ μ → w.1 x = w₁.1 x ∧ w.1 x = w₁.1 x := fun x hx =>
      ⟨by rw [hw₁def, Function.update_of_ne hx], by rw [hw₁def, Function.update_of_ne hx]⟩
    have hμ : w.1 μ = w.1 μ • w₁.1 μ + (0 : ℂ) • w₁.1 μ := by
      rw [hw₁def, Function.update_self, zero_smul, add_zero, smul_eq_mul, mul_one]
    rw [(RestrictedTensorProduct.tprod ℂ _).map_relation w w₁ w₁ μ (w.1 μ) 0 hagree hμ,
      zero_smul, add_zero, ih w₁ hw₁, smul_smul, hsplit w, hsplit w₁]
    congr 2
    rw [hw₁def, Function.update_self, one_mul]
    exact finprod_congr fun x => finprod_congr fun hx => (hagree x hx).1.symm

/-- In `⊗'_v ℂ`, `⊗_v w_v = (∏_v w_v) • ⊗_v 1`. -/
theorem tprod_eq_smul (ι : Type*) (w : RestrictedTensorProduct.Tuple (fun _ : ι => (1 : ℂ))) :
    RestrictedTensorProduct.tprod ℂ _ w =
      (∏ᶠ x, w.1 x) • RestrictedTensorProduct.tprod ℂ _ (onesTuple ι) := by
  have hfin : {x | ¬ w.1 x = 1}.Finite := eventually_cofinite.1 w.2
  exact tprod_eq_smul_of_finset ι hfin.toFinset w fun x hx => by
    by_contra h; exact hx (hfin.mem_toFinset.2 h)

/-- `⊗'_{1} ℂ ≃ ℂ` over any set of places: `⊗_v w_v ↦ ∏_v w_v`, inverse `c ↦ c • ⊗_v 1`. -/
noncomputable def lineEquiv (ι : Type*) :
    RestrictedTensorProduct ℂ (fun _ : ι => ℂ) (fun _ => 1) ≃ₗ[ℂ] ℂ :=
  LinearEquiv.ofLinearMap (RestrictedTensorProduct.lift (lineProd ι))
    (LinearMap.toSpanSingleton ℂ _ (RestrictedTensorProduct.tprod ℂ _ (onesTuple ι)))
    (LinearMap.ext_ring (by
      change RestrictedTensorProduct.lift (lineProd ι)
        ((1 : ℂ) • RestrictedTensorProduct.tprod ℂ _ (onesTuple ι)) = 1
      rw [one_smul, RestrictedTensorProduct.lift_tprod]
      exact finprod_one))
    (Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun w => LinearMap.ext_ring (by
      change RestrictedTensorProduct.lift (lineProd ι) (RestrictedTensorProduct.tprod ℂ _ w) •
        RestrictedTensorProduct.tprod ℂ _ (onesTuple ι) = RestrictedTensorProduct.tprod ℂ _ w
      rw [RestrictedTensorProduct.lift_tprod]
      exact (tprod_eq_smul ι w).symm)))

/-- The restricted product of copies of `ℤˣ` over the places `ℕ`, with respect to `ℤˣ`. -/
abbrev GN : Type := Πʳ _ : ℕ, [ℤˣ, (⊤ : Subgroup ℤˣ)]

/-- The subgroup of `GN` of the elements trivial at every place of `s`. -/
def fixSubgroup (s : Finset ℕ) : Subgroup GN where
  carrier := {g | ∀ i ∈ s, g i = 1}
  mul_mem' ha hb i hi := by rw [mul_apply, ha i hi, hb i hi, one_mul]
  one_mem' _ _ := rfl
  inv_mem' ha i hi := by rw [inv_apply, ha i hi, inv_one]

/-- `fixSubgroup s` is open. -/
theorem isOpen_fixSubgroup (s : Finset ℕ) : IsOpen (fixSubgroup s : Set GN) := by
  have : (fixSubgroup s : Set GN) = ⋂ i ∈ s, (fun g : GN => g i) ⁻¹' {1} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    rfl
  rw [this]
  exact isOpen_biInter_finset fun i _ => (isOpen_discrete _).preimage (continuous_eval i)

/-- `fixSubgroup s` is compact: it is the image of a closed subset of `∏_v ℤˣ`. -/
theorem isCompact_fixSubgroup (s : Finset ℕ) : IsCompact (fixSubgroup s : Set GN) := by
  let A : ℕ → Set ℤˣ := fun _ => ((⊤ : Subgroup ℤˣ) : Set ℤˣ)
  have hC : IsCompact {x : ∀ i, A i | ∀ i ∈ s, (x i : ℤˣ) = 1} := by
    refine IsClosed.isCompact ?_
    have : {x : ∀ i, A i | ∀ i ∈ s, (x i : ℤˣ) = 1} = ⋂ i ∈ s, {x | (x i : ℤˣ) = 1} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [this]
    exact isClosed_biInter fun i _ =>
      isClosed_eq (continuous_subtype_val.comp (continuous_apply i)) continuous_const
  convert hC.image (isEmbedding_structureMap (R := fun _ : ℕ => ℤˣ) (A := A)
    (𝓕 := cofinite)).continuous using 1
  ext g
  refine ⟨fun hg => ⟨fun i => ⟨g i, Subgroup.mem_top _⟩, hg,
    RestrictedProduct.ext _ _ fun _ => rfl⟩, ?_⟩
  rintro ⟨x, hx, rfl⟩
  exact hx

/-- `GN` is in Casselman's regime: the `fixSubgroup s` form a basis of neighbourhoods of `1`. -/
theorem compactOpenBasis_GN : Subgroup.CompactOpenBasis GN := by
  refine ⟨fun t => ⟨fun ht => ?_, fun ⟨K, hK, hKt⟩ =>
    Filter.mem_of_superset (hK.1.mem_nhds K.one_mem) hKt⟩⟩
  let A : ℕ → Set ℤˣ := fun _ => ((⊤ : Subgroup ℤˣ) : Set ℤˣ)
  let x₁ : ∀ i, A i := fun _ => ⟨1, Subgroup.mem_top _⟩
  have h₁ : structureMap (fun _ : ℕ => ℤˣ) A cofinite x₁ = 1 :=
    RestrictedProduct.ext _ _ fun _ => rfl
  rw [← h₁, nhds_eq_map_structureMap (fun _ => isOpen_discrete _), Filter.mem_map, nhds_pi,
    Filter.mem_pi] at ht
  obtain ⟨I, hI, u, hu, hIu⟩ := ht
  refine ⟨fixSubgroup hI.toFinset, ⟨isOpen_fixSubgroup _, isCompact_fixSubgroup _⟩,
    fun g hg => ?_⟩
  have hx : structureMap (fun _ : ℕ => ℤˣ) A cofinite (fun i => ⟨g i, Subgroup.mem_top _⟩) = g :=
    RestrictedProduct.ext _ _ fun _ => rfl
  rw [← hx]
  refine hIu fun i hi => ?_
  have : (⟨g i, Subgroup.mem_top _⟩ : A i) = x₁ i := Subtype.ext (hg i (hI.mem_toFinset.2 hi))
  rw [this]
  exact mem_of_mem_nhds (hu i)

/-- The evaluation `GN → ℤˣ` at the place `0`. -/
abbrev evalN : GN →* ℤˣ := evalMonoidHom (fun _ : ℕ => ℤˣ) 0

/-- The character `g ↦ sign(g_0)` of `GN` on `ℂ` is admissible. -/
theorem isAdmissible_signN : Representation.IsAdmissible (signRep.comp evalN) :=
  ⟨⟨compactOpenBasis_GN, fun _ => ⟨fixSubgroup {0}, isOpen_fixSubgroup _, fun k hk => by
    rw [MonoidHom.coe_comp, Function.comp_apply, evalMonoidHom_apply,
      hk 0 (Finset.mem_singleton_self 0), map_one, Module.End.one_apply]⟩⟩,
    fun _ _ _ => inferInstance⟩

/-- The local representations of the model: the sign character at the place `0`, the trivial
character at every other place. -/
def placeRep : ℕ → Representation ℂ ℤˣ ℂ
  | 0 => signRep
  | _ + 1 => Representation.trivial ℂ ℤˣ ℂ

/-- `⊗_v σ_v(g_v) x_v = sign(g_0) • ⊗_v x_v`: the tuples differ only at the place `0`. -/
theorem tprod_placeRep (g : GN) (x : RestrictedTensorProduct.Tuple (fun _ : ℕ => (1 : ℂ))) (h) :
    RestrictedTensorProduct.tprod ℂ (fun _ : ℕ => (1 : ℂ)) ⟨fun v => placeRep v (g v) (x.1 v), h⟩ =
      (((g 0 : ℤˣ) : ℤ) : ℂ) • RestrictedTensorProduct.tprod ℂ _ x := by
  rw [(RestrictedTensorProduct.tprod ℂ _).map_relation _ x x 0 (((g 0 : ℤˣ) : ℤ) : ℂ) 0
    (fun i hi => ?_) (by rw [zero_smul, add_zero]; rfl), zero_smul, add_zero]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  exact ⟨rfl, rfl⟩

/-- The decomposition `χ ≅ ⊗'_{()} χ` of a character of `GU` pulled back from `ℤˣ`. -/
noncomputable def charDecomposition (χ : Representation ℂ ℤˣ ℂ) :
    RestrictedTensorDecomposition.{0, 0} (G := fun _ : Unit => ℤˣ) (K := fun _ => ⊤)
      (χ.comp evalU) where
  W _ := ℂ
  σ _ := χ
  e _ := 1
  spherical := eventually_cofinite.2 (Set.toFinite _)
  equiv := equivU
  map_tprod g x := by
    simp only [equivU, LinearEquiv.coe_ofLinearMap, RestrictedTensorProduct.lift_tprod, evalUnit,
      RestrictedMultilinearMap.coe_mk, MonoidHom.coe_comp, Function.comp_apply,
      evalMonoidHom_apply]

/-- The decomposition `ρ ≅ ⊗'_{v ∈ ℕ} σ_v` of `ρ(g) = sign(g_0)`, with `σ_0 = sign`,
`σ_v = 1` for `v ≠ 0`, and `e_v = 1` at every place: spherical at every `v ≠ 0`, and not `ℤˣ`-fixed
at `v = 0`. -/
noncomputable def signDecomposition :
    RestrictedTensorDecomposition.{0, 0} (G := fun _ : ℕ => ℤˣ) (K := fun _ => ⊤)
      (signRep.comp evalN) where
  W _ := ℂ
  σ := placeRep
  e _ := 1
  spherical := (eventually_cofinite_ne 0).mono fun _ hv => ⟨one_ne_zero, fun _ _ => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv
    rfl⟩
  equiv := lineEquiv ℕ
  map_tprod g x := by
    rw [tprod_placeRep, map_smul]
    rfl

/-- At one place, the local component of the global sign character is the sign
character, which has no nonzero `ℤˣ`-fixed vector: the spherical condition is met only because it
is asked at almost all places (here, vacuously, at one place). -/
theorem isLocalComponent_sign :
    IsLocalComponent (G := fun _ : Unit => ℤˣ) (K := fun _ => ⊤) (signRep.comp evalU) ()
      signRep :=
  ⟨⟨isIrreducible_complex _, isAdmissible_complex isOpen_one_GU _⟩,
    ⟨isIrreducible_complex _, isAdmissible_complex (isOpen_discrete _) _⟩,
    { charDecomposition signRep with spherical := eventually_cofinite.2 (Set.toFinite _) },
    ⟨Representation.Equiv.refl signRep⟩⟩

/-- Non-instance: the sign character is not the local component of the trivial representation
of the one-place restricted product, although it is irreducible admissible. -/
theorem not_isLocalComponent_trivial_sign :
    ¬ IsLocalComponent (G := fun _ : Unit => ℤˣ) (K := fun _ => ⊤)
      (Representation.trivial ℂ GU ℂ) () signRep := by
  rintro ⟨-, -, D, ⟨f⟩⟩
  let g : GU := ⟨fun _ => -1, eventually_cofinite.2 (Set.toFinite _)⟩
  have key : ∀ w : D.W (), D.σ () (-1) w = w := fun w => by
    let x : RestrictedTensorProduct.Tuple D.e :=
      ⟨fun u => match u with | () => w, eventually_cofinite.2 (Set.toFinite _)⟩
    have h := D.map_tprod g x
    rw [Representation.trivial_apply] at h
    have := congrArg (RestrictedTensorProduct.lift (evalUnit D.e)) (D.equiv.injective h)
    simp only [RestrictedTensorProduct.lift_tprod, evalUnit,
      RestrictedMultilinearMap.coe_mk] at this
    exact this.symm
  obtain ⟨w, hw⟩ := EquivLike.surjective f 1
  have h := Representation.IntertwiningMap.isIntertwining (f := f.toIntertwiningMap)
    (g := -1) (v := w)
  rw [Representation.Equiv.coe_toIntertwiningMap, key, hw, signRep_neg_one,
    eq_neg_iff_add_eq_zero, one_add_one_eq_two] at h
  exact two_ne_zero h

/-- The restricted product of two copies of `ℤˣ` with respect to `ℤˣ` itself. -/
abbrev GB : Type := Πʳ _ : Bool, [ℤˣ, (⊤ : Subgroup ℤˣ)]

/-- Degenerate case: the zero representation has no local component, at any place, whatever the
candidate `σ`. -/
theorem not_isLocalComponent_zero {E : Type} [AddCommGroup E] [Module ℂ E]
    (σ : Representation ℂ ℤˣ E) :
    ¬ IsLocalComponent (G := fun _ : Bool => ℤˣ) (K := fun _ => ⊤)
      (Representation.trivial ℂ GB PUnit) false σ :=
  fun h => not_isIrreducible_punit _ h.1.1

/-- At infinitely many places: the local component at `0` of `ρ(g) = sign(g_0)` is the
sign character. -/
theorem isLocalComponent_sign_nat :
    IsLocalComponent (G := fun _ : ℕ => ℤˣ) (K := fun _ => ⊤) (signRep.comp evalN) 0 signRep :=
  ⟨⟨isIrreducible_complex _, isAdmissible_signN⟩,
    ⟨isIrreducible_complex _, isAdmissible_complex (isOpen_discrete _) _⟩,
    signDecomposition, ⟨Representation.Equiv.refl signRep⟩⟩

end Representation.LocalComponentSanity
