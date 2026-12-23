/-
A criterion for a monoidal functor between multifusion categories to be an equivalence.
-/
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Connected
import Canon.Lemmas.TensorCat.MoritaCentre.EquivalenceCriterion

/-!
# Monoidal functors compatible with the centres

Let `F : P ⥤ E` be a linear monoidal functor between multifusion categories, the centre of the
first having scalar endomorphisms of the unit object. Suppose that the value at every central
object of `P` carries a half-braiding that agrees with the image of that of the object, that every
central object of `E` is such a value, and that no idempotent of the unit object of `E` other
than `0` and `1` commutes with the values of `F`. Then `F` is an equivalence.

* `TensorCat.KongZheng.IsCentreCompatible F`: the first two conditions.
* `TensorCat.KongZheng.isEquivalence_of_isCentreCompatible`: the criterion.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace TensorCat.KongZheng

open DrinfeldCenter (forget halfBraiding halfBraiding_naturality)

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
  {E : Type u₂} [Category.{v₂} E] [MonoidalCategory E] (F : P ⥤ E) [F.Monoidal]

/-- The value of `F` at every central object carries a half-braiding that agrees with the image
of that of the object, and every central object of the target is isomorphic to such a value. -/
structure IsCentreCompatible : Prop where
  /-- The values at central objects carry compatible half-braidings. -/
  exists_lift (Y : DrinfeldCenter P) : ∃ (W : DrinfeldCenter E)
    (e : (forget E).obj W ≅ F.obj ((forget P).obj Y)), ∀ d : P,
      e.hom ▷ F.obj d ≫ μ F ((forget P).obj Y) d ≫ F.map (halfBraiding Y d).hom =
        (halfBraiding W (F.obj d)).hom ≫ F.obj d ◁ e.hom ≫ μ F d ((forget P).obj Y)
  /-- Every central object of the target is a value at a central object. -/
  exists_iso (W : DrinfeldCenter E) : ∃ Y : DrinfeldCenter P,
    Nonempty ((forget E).obj W ≅ F.obj ((forget P).obj Y))

variable {F}

/-- A morphism out of the unit object absorbs the loops of central objects with a retraction of
their unit. -/
theorem comp_map_loop (hF : IsCentreCompatible F) {Y : DrinfeldCenter P}
    (s : 𝟙_ P ⟶ (forget P).obj Y) (φ : (forget P).obj Y ⟶ 𝟙_ P) (hsφ : s ≫ φ = 𝟙 _) (d : P)
    (g : F.obj (𝟙_ P) ⟶ F.obj d) :
    g ≫ F.map ((λ_ d).inv ≫ s ▷ d ≫ (halfBraiding Y d).hom ≫ d ◁ φ ≫ (ρ_ d).hom) = g := by
  obtain ⟨W, e, he⟩ := hF.exists_lift Y
  rw [← cancel_epi (ε F)]
  rw [← Category.assoc]
  generalize ε F ≫ g = ν
  let σ : 𝟙_ E ⟶ (forget E).obj W := ε F ≫ F.map s ≫ e.inv
  have h1 : F.map (s ▷ d) = δ F (𝟙_ P) d ≫ F.map s ▷ F.obj d ≫ μ F _ d := by
    rw [μ_natural_left, Functor.Monoidal.δ_μ_assoc]
  have h2 : F.map ((λ_ d).inv ≫ s ▷ d ≫ (halfBraiding Y d).hom) =
      (λ_ (F.obj d)).inv ≫ σ ▷ F.obj d ≫ (halfBraiding W (F.obj d)).hom ≫
        F.obj d ◁ e.hom ≫ μ F d ((forget P).obj Y) := by
    rw [← he d, F.map_comp, F.map_comp, h1, Functor.Monoidal.map_leftUnitor_inv]
    simp only [σ, comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc,
      Functor.Monoidal.μ_δ_assoc]
  have h3 : F.map (d ◁ φ ≫ (ρ_ d).hom) =
      δ F d ((forget P).obj Y) ≫ F.obj d ◁ (F.map φ ≫ η F) ≫ (ρ_ (F.obj d)).hom := by
    rw [F.map_comp, Functor.Monoidal.map_rightUnitor, Functor.Monoidal.map_whiskerLeft]
    simp
  have h4 : σ ≫ e.hom ≫ F.map φ ≫ η F = 𝟙 _ := by
    simp only [σ, Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp_assoc, hsφ,
      CategoryTheory.Functor.map_id, Category.id_comp, Functor.Monoidal.ε_η]
  have h5 := halfBraiding_naturality W ν
  rw [DrinfeldCenter.halfBraiding_tensorUnit_hom] at h5
  calc ν ≫ F.map ((λ_ d).inv ≫ s ▷ d ≫ (halfBraiding Y d).hom ≫ d ◁ φ ≫ (ρ_ d).hom)
      = (ν ≫ (λ_ (F.obj d)).inv) ≫ σ ▷ F.obj d ≫ (halfBraiding W (F.obj d)).hom ≫
          F.obj d ◁ (e.hom ≫ F.map φ ≫ η F) ≫ (ρ_ (F.obj d)).hom := by
        rw [show (λ_ d).inv ≫ s ▷ d ≫ (halfBraiding Y d).hom ≫ d ◁ φ ≫ (ρ_ d).hom =
          ((λ_ d).inv ≫ s ▷ d ≫ (halfBraiding Y d).hom) ≫ d ◁ φ ≫ (ρ_ d).hom by
            simp only [Category.assoc], F.map_comp, h2, h3]
        simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp,
          Functor.Monoidal.μ_δ_assoc]
    _ = (λ_ (𝟙_ E)).inv ≫ σ ▷ 𝟙_ E ≫ ((forget E).obj W ◁ ν ≫ (halfBraiding W (F.obj d)).hom) ≫
          F.obj d ◁ (e.hom ≫ F.map φ ≫ η F) ≫ (ρ_ (F.obj d)).hom := by
        simp only [Category.assoc]
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
    _ = (σ ≫ e.hom ≫ F.map φ ≫ η F) ≫ ν := by
        rw [h5]
        simp only [Category.assoc]
        rw [← whisker_exchange_assoc]
        monoidal
    _ = ν := by rw [h4, Category.id_comp]

/-- On an object that is the value at a central object, the endomorphisms of the unit object act
in the same way from both sides, so different components act with product zero. -/
theorem unitMul_centreValue_eq_zero [Preadditive E] [MonoidalPreadditive E]
    (hF : IsCentreCompatible F) (Y : DrinfeldCenter P)
    {a b : UnitComponent E} (hab : a.idem ≫ b.idem = 0) :
    unitLeftMul a.idem (F.obj ((forget P).obj Y)) ≫
      unitRightMul b.idem (F.obj ((forget P).obj Y)) = 0 := by
  obtain ⟨W, e, -⟩ := hF.exists_lift Y
  rw [← cancel_epi e.hom, ← unitLeftMul_naturality_assoc, ← unitRightMul_naturality,
    ← DrinfeldCenter.unitLeftMul_forget W b.idem, ← Category.assoc (unitLeftMul a.idem _),
    ← unitLeftMul_comp, hab, comp_zero]
  have hz : ∀ x : E, unitLeftMul (0 : 𝟙_ E ⟶ 𝟙_ E) x = 0 := fun x => by simp [unitLeftMul]
  rw [hz, zero_comp]

variable (k : Type w) [Field k] [IsAlgClosed k] [Preadditive P] [Linear k P]
  [MonoidalPreadditive P] [MonoidalLinear k P] [IsMultifusion k P]
  [Preadditive E] [Linear k E] [MonoidalPreadditive E] [MonoidalLinear k E] [IsMultifusion k E]
  [F.Additive] [F.Linear k]
  (hP : ∀ f : 𝟙_ (DrinfeldCenter P) ⟶ 𝟙_ (DrinfeldCenter P), ∃ t : k, f = t • 𝟙 _)
  (hE : 𝟙 (𝟙_ E) ≠ 0)

attribute [local instance] Functor.Monoidal.mapExactPairing

omit [Linear k E] [MonoidalLinear k E] [IsMultifusion k E] [F.Linear k] in
include hP hE k in
/-- A monoidal functor out of a connected multifusion category to a category with nonzero unit
is faithful. -/
theorem faithful_of_connected : F.Faithful := by
  let _ : RigidCategory P := IsMultitensor.rigidCategory k P
  obtain ⟨n, c, -, hsum, -⟩ := exists_fin_unitComponent k (C := P)
  -- no component is killed
  have hc : ∀ i, F.map (c i).idem ≠ 0 := by
    intro i hi
    apply hE
    have hall : ∀ j, F.map (c j).idem = 0 := by
      intro j
      obtain ⟨d, hd⟩ := exists_idem_unitMul_ne_zero k hP (c i) (c j)
      let p := unitLeftMul (c i).idem d ≫ unitRightMul (c j).idem d
      let m : 𝟙_ P ⟶ (ᘁd : P) ⊗ d := η_ (ᘁd : P) d ≫ (ᘁd : P) ◁ p
      have hjm : (c j).idem ≫ m = m := by
        have h1 : m ≫ unitRightMul (c j).idem ((ᘁd : P) ⊗ d) = m := by
          rw [unitRightMul_tensorObj]
          simp only [m, p, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
            ← unitRightMul_comp, (c j).idem_comp_idem]
        rw [← unitRightMul_naturality, unitRightMul_tensorUnit] at h1
        exact h1
      obtain ⟨r, hr⟩ := exists_comp_eq_idem k (c j) m hjm
        fun h => hd (eq_zero_of_coevaluation_whiskerLeft _ _ p h)
      have hp : F.map p = 0 := by
        rw [F.map_comp, ← unitLeftMul_unitEndMap]
        simp [unitEndMap, hi, unitLeftMul]
      rw [← hr, F.map_comp]
      simp only [m, F.map_comp, Functor.Monoidal.map_whiskerLeft, hp,
        MonoidalPreadditive.whiskerLeft_zero, zero_comp, comp_zero]
    have h1 : F.map (𝟙 (𝟙_ P)) = 0 := by
      rw [← hsum, F.map_sum]
      exact Finset.sum_eq_zero fun j _ => hall j
    rw [← Functor.Monoidal.ε_η (F := F), ← Category.id_comp (η F), ← F.map_id, h1, zero_comp,
      comp_zero]
  refine ⟨fun {X Y f g} hfg => sub_eq_zero.1 ?_⟩
  have h0 : F.map (f - g) = 0 := by rw [F.map_sub, hfg, sub_self]
  generalize f - g = u at h0
  obtain ⟨v, hv⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k u
  -- the idempotent of `u` is killed
  have hp : F.map (u ≫ v) = 0 := by rw [F.map_comp, h0, zero_comp]
  let μX : 𝟙_ P ⟶ X ⊗ Xᘁ := η_ X Xᘁ ≫ (u ≫ v) ▷ Xᘁ
  have hμ : μX = 0 := by
    rw [← Category.id_comp μX, ← hsum, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun i _ => by_contra fun hne => hc i ?_
    obtain ⟨r, hr⟩ := exists_comp_eq_idem k (c i) ((c i).idem ≫ μX)
      (by rw [← Category.assoc, (c i).idem_comp_idem]) hne
    rw [← hr]
    simp only [μX, F.map_comp, Functor.Monoidal.map_whiskerRight, h0, zero_comp, comp_zero,
      MonoidalPreadditive.zero_whiskerRight]
  have huv := eq_zero_of_coevaluation_whiskerRight X Xᘁ (u ≫ v) hμ
  rw [← hv, ← Category.assoc, huv, zero_comp]

variable (hinv : ∀ q : 𝟙_ E ⟶ 𝟙_ E, q ≫ q = q →
    (∀ d : P, unitLeftMul q (F.obj d) = unitRightMul q (F.obj d)) → q = 0 ∨ q = 𝟙 _)

omit [MonoidalPreadditive P] [MonoidalLinear k P] [MonoidalLinear k E] [F.Additive]
  [F.Linear k] in
include hinv k in
/-- Any two components of the target are joined by a value of the functor. -/
theorem exists_obj_unitMul_ne_zero (a b : UnitComponent E) :
    ∃ d : P, unitLeftMul a.idem (F.obj d) ≫ unitRightMul b.idem (F.obj d) ≠ 0 := by
  classical
  let _ : RigidCategory P := IsMultitensor.rigidCategory k P
  obtain ⟨n, c, horth, hsum, hall⟩ := exists_fin_unitComponent k (C := E)
  obtain ⟨a', ha⟩ := hall a
  obtain ⟨b', hb⟩ := hall b
  let S : Finset (Fin n) := Finset.univ.filter fun i => ∃ d : P,
    unitLeftMul a.idem (F.obj d) ≫ unitRightMul (c i).idem (F.obj d) ≠ 0
  have hε : ∀ e : 𝟙_ E ⟶ 𝟙_ E, unitLeftMul e (F.obj (𝟙_ P)) = η F ≫ e ≫ ε F ∧
      unitRightMul e (F.obj (𝟙_ P)) = η F ≫ e ≫ ε F := fun e => by
    constructor
    · rw [← unitLeftMul_tensorUnit e, unitLeftMul_naturality, unitLeftMul_tensorUnit,
        Functor.Monoidal.η_ε_assoc]
    · rw [← unitRightMul_tensorUnit e, unitRightMul_naturality, unitRightMul_tensorUnit,
        Functor.Monoidal.η_ε_assoc]
  have haa : a' ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, 𝟙_ P, fun h => by
    rw [← ha, (hε _).1, (hε _).2] at h
    apply (c a').idem_ne_zero
    have h' := congrArg (fun t => ε F ≫ t ≫ η F) h
    simpa [(c a').idem_comp_idem] using h'⟩
  have hstep : ∀ (i j : Fin n) (x : P), i ∈ S →
      unitLeftMul (c i).idem (F.obj x) ≫ unitRightMul (c j).idem (F.obj x) ≠ 0 → j ∈ S := by
    intro i j x hi hne
    obtain ⟨d, hd⟩ := (Finset.mem_filter.1 hi).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, d ⊗ x, fun h0 =>
      unitMul_tensorObj_ne_zero k a (c i) (c j) hd hne ?_⟩
    rw [← cancel_mono (μ F d x), Category.assoc, unitRightMul_naturality,
      ← Category.assoc, unitLeftMul_naturality, Category.assoc, h0, comp_zero, zero_comp]
  have hout : ∀ i ∈ S, ∀ j ∉ S, ∀ x : P,
      unitLeftMul (c i).idem (F.obj x) ≫ unitRightMul (c j).idem (F.obj x) = 0 ∧
        unitLeftMul (c j).idem (F.obj x) ≫ unitRightMul (c i).idem (F.obj x) = 0 :=
    fun i hi j hj x => ⟨by_contra fun hne => hj (hstep i j x hi hne), by_contra fun hne =>
      hj (hstep i j (ᘁx : P) hi (unitMul_dual_ne_zero (d' := F.obj (ᘁx : P)) _ _ hne))⟩
  let r : 𝟙_ E ⟶ 𝟙_ E := ∑ i ∈ S, (c i).idem
  have hrr : r ≫ r = r := by
    simp only [r, Preadditive.sum_comp, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single_of_mem i hi fun j _ hj => horth _ _ hj, (c i).idem_comp_idem]
  have hr : ∀ d : P, unitLeftMul r (F.obj d) = unitRightMul r (F.obj d) := by
    intro d
    calc unitLeftMul r (F.obj d)
        = unitLeftMul r (F.obj d) ≫ unitRightMul (∑ i, (c i).idem) (F.obj d) := by
          rw [hsum]; simp [unitRightMul]
      _ = ∑ i ∈ S, ∑ j ∈ S,
            unitLeftMul (c i).idem (F.obj d) ≫ unitRightMul (c j).idem (F.obj d) := by
          simp only [r, unitLeftMul_sum, unitRightMul_sum, Preadditive.sum_comp,
            Preadditive.comp_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i hi => ?_
          exact (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => (hout i hi j hj d).1).symm
      _ = unitLeftMul (∑ i, (c i).idem) (F.obj d) ≫ unitRightMul r (F.obj d) := by
          simp only [r, unitLeftMul_sum, unitRightMul_sum, Preadditive.sum_comp,
            Preadditive.comp_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j hj => ?_
          exact Finset.sum_subset (Finset.subset_univ S) fun i _ hi => (hout j hj i hi d).2
      _ = unitRightMul r (F.obj d) := by rw [hsum]; simp [unitLeftMul]
  have hr1 : r = 𝟙 _ := (hinv r hrr hr).resolve_left fun h0 => by
    apply (c a').idem_ne_zero
    have : r ≫ (c a').idem = (c a').idem := by
      simp only [r, Preadditive.sum_comp]
      rw [Finset.sum_eq_single_of_mem a' haa fun i _ hi => horth i a' hi, (c a').idem_comp_idem]
    rw [← this, h0, zero_comp]
  by_contra hnone
  push Not at hnone
  apply (c b').idem_ne_zero
  have hbS : b' ∉ S := fun hb' => by
    obtain ⟨d, hd⟩ := (Finset.mem_filter.1 hb').2
    exact hd (hb ▸ hnone d)
  rw [← Category.id_comp (c b').idem, ← hr1]
  simp only [r, Preadditive.sum_comp]
  exact Finset.sum_eq_zero fun i hi => horth i b' fun e => hbS (e ▸ hi)

omit [MonoidalLinear k E] in
include hP hE hinv k in
/-- Every endomorphism of the unit object of the target comes from one of the source. -/
theorem exists_unitEndMap_eq (hF : IsCentreCompatible F) (g : 𝟙_ E ⟶ 𝟙_ E) :
    ∃ e : 𝟙_ P ⟶ 𝟙_ P, unitEndMap F e = g := by
  classical
  have : F.Faithful := faithful_of_connected k hP hE
  obtain ⟨n, c, horth, hsum, -⟩ := exists_fin_unitComponent k (C := P)
  obtain ⟨m, z, hzorth, hzsum, -⟩ := exists_fin_unitComponent k (C := E)
  have hzero : unitEndMap F 0 = 0 := by simp [unitEndMap]
  -- two components of the target under the same component of the source are equal
  have huniq : ∀ i (a b : UnitComponent E), unitEndMap F (c i).idem ≫ a.idem = a.idem →
      unitEndMap F (c i).idem ≫ b.idem = b.idem → a.idem ≫ b.idem ≠ 0 := by
    intro i a b hia hib hab
    obtain ⟨d, hd⟩ := exists_obj_unitMul_ne_zero k hinv a b
    apply hd
    let p := unitLeftMul (c i).idem d ≫ unitRightMul (c i).idem d
    have hpp : p ≫ p = p := by
      simp only [p, Category.assoc]
      rw [← unitLeftMul_naturality_assoc, ← Category.assoc, ← unitLeftMul_comp,
        ← unitRightMul_comp, (c i).idem_comp_idem]
    have : IsIdempotentComplete P := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
    obtain ⟨V, ι, π, hιπ, hπι⟩ := IsIdempotentComplete.idempotents_split d p hpp
    have hιp : ι ≫ p = ι := by rw [← hπι, ← Category.assoc, hιπ, Category.id_comp]
    have hl : unitLeftMul (c i).idem V = 𝟙 V := by
      have h1 : ι ≫ unitLeftMul (c i).idem d = ι := by
        conv_lhs => rw [← hιp]
        simp only [p, Category.assoc]
        rw [← unitLeftMul_naturality, ← Category.assoc (unitLeftMul (c i).idem d),
          ← unitLeftMul_comp, (c i).idem_comp_idem]
        exact hιp
      have h2 := unitLeftMul_naturality (c i).idem ι
      rw [h1] at h2
      calc unitLeftMul (c i).idem V = (unitLeftMul (c i).idem V ≫ ι) ≫ π := by
            rw [Category.assoc, hιπ, Category.comp_id]
        _ = 𝟙 V := by rw [h2, hιπ]
    have hr : unitRightMul (c i).idem V = 𝟙 V := by
      have h1 : ι ≫ unitRightMul (c i).idem d = ι := by
        conv_lhs => rw [← hιp]
        simp only [p, Category.assoc]
        rw [← unitRightMul_comp, (c i).idem_comp_idem]
        exact hιp
      have h2 := unitRightMul_naturality (c i).idem ι
      rw [h1] at h2
      calc unitRightMul (c i).idem V = (unitRightMul (c i).idem V ≫ ι) ≫ π := by
            rw [Category.assoc, hιπ, Category.comp_id]
        _ = 𝟙 V := by rw [h2, hιπ]
    have hV : ∀ e : 𝟙_ P ⟶ 𝟙_ P, unitLeftMul e V = unitRightMul e V := by
      intro e
      obtain ⟨t, ht⟩ := Column.exists_comp_idem_eq_smul k (c i) e
      rw [← Category.comp_id (unitLeftMul e V), ← hl, ← unitLeftMul_comp, ht,
        ← Category.comp_id (unitRightMul e V), ← hr, ← unitRightMul_comp, ht]
      have h1 : unitLeftMul (t • (c i).idem) V = t • unitLeftMul (c i).idem V := by
        simp [unitLeftMul]
      have h2 : unitRightMul (t • (c i).idem) V = t • unitRightMul (c i).idem V := by
        simp [unitRightMul]
      rw [h1, h2, hl, hr]
    obtain ⟨Y, u, v, huv⟩ := MoritaCentre.exists_retract_forget_of_unitMul_eq k hV
    have hFp : F.map p = F.map (π ≫ u) ≫ F.map (v ≫ ι) := by
      rw [← F.map_comp, Category.assoc, reassoc_of% huv, hπι]
    calc unitLeftMul a.idem (F.obj d) ≫ unitRightMul b.idem (F.obj d)
        = (unitLeftMul a.idem (F.obj d) ≫ unitRightMul b.idem (F.obj d)) ≫ F.map p := by
          rw [F.map_comp, ← unitLeftMul_unitEndMap, ← unitRightMul_unitEndMap, Category.assoc,
            ← unitLeftMul_naturality_assoc, ← Category.assoc, ← unitLeftMul_comp,
            ← unitRightMul_comp, unit_end_comm a.idem, hia, unit_end_comm b.idem, hib]
      _ = 0 := by
          rw [hFp, Category.assoc, unitRightMul_naturality_assoc, unitLeftMul_naturality_assoc,
            reassoc_of% unitMul_centreValue_eq_zero hF Y hab, zero_comp, comp_zero]
  -- each component of the source gives a component of the target
  have hcomp : ∀ i, ∃ a, unitEndMap F (c i).idem = (z a).idem := by
    intro i
    have hne : unitEndMap F (c i).idem ≠ 0 := fun h0 => (c i).idem_ne_zero (F.map_injective (by
      rw [F.map_zero, ← cancel_epi (ε F), ← cancel_mono (η F)]
      simpa [unitEndMap] using h0))
    have hidem : unitEndMap F (c i).idem ≫ unitEndMap F (c i).idem =
        unitEndMap F (c i).idem := by rw [← unitEndMap_comp, (c i).idem_comp_idem]
    have hcases : ∀ a, unitEndMap F (c i).idem ≫ (z a).idem = 0 ∨
        unitEndMap F (c i).idem ≫ (z a).idem = (z a).idem := fun a => by
      rcases (z a).idem_comp_eq_zero_or_eq _ hidem with h | h
      · exact Or.inl ((unit_end_comm _ _).trans h)
      · exact Or.inr ((unit_end_comm _ _).trans h)
    obtain ⟨a, ha⟩ : ∃ a, unitEndMap F (c i).idem ≫ (z a).idem = (z a).idem := by
      by_contra hall
      push Not at hall
      apply hne
      rw [← Category.comp_id (unitEndMap F (c i).idem), ← hzsum, Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun a _ => (hcases a).resolve_right (hall a)
    refine ⟨a, ?_⟩
    rw [← Category.comp_id (unitEndMap F (c i).idem), ← hzsum, Preadditive.comp_sum,
      Finset.sum_eq_single a (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ a) h), ha]
    exact (hcases b).resolve_right fun hb' =>
      huniq i (z a) (z b) ha hb' (hzorth a b hb.symm)
  choose σ hσ using hcomp
  choose t ht using fun a => Column.exists_comp_idem_eq_smul k (z a) g
  refine ⟨∑ i, t (σ i) • (c i).idem, ?_⟩
  calc unitEndMap F (∑ i, t (σ i) • (c i).idem) = ∑ i, t (σ i) • (z (σ i)).idem := by
        simp only [← hσ, unitEndMap, F.map_sum, F.map_smul, Preadditive.sum_comp,
          Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul]
    _ = ∑ i, g ≫ unitEndMap F (c i).idem := Finset.sum_congr rfl fun i _ => by rw [hσ, ht]
    _ = g ≫ unitEndMap F (∑ i, (c i).idem) := by
        simp only [unitEndMap, F.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    _ = g := by rw [hsum, unitEndMap_id, Category.comp_id]

attribute [local instance] CategoryTheory.Functor.Monoidal.mapExactPairing

omit [MonoidalLinear k E] in
include hP hE hinv k in
/-- The functor is full. -/
theorem full_of_isCentreCompatible (hF : IsCentreCompatible F) : F.Full := by
  let _ : RigidCategory P := IsMultitensor.rigidCategory k P
  obtain ⟨Y, s, φ, hsφ, hloop⟩ := MoritaCentre.exists_central_loop k (C := P)
  refine full_of_full_unit F (fun X => ⟨Xᘁ, ⟨inferInstance⟩⟩) fun d g => ?_
  suffices key : ∀ f ∈ AddSubmonoid.closure
      {f : d ⟶ d | ∃ (a : d ⟶ 𝟙_ P) (b : 𝟙_ P ⟶ d), f = a ≫ b},
      ∃ h : 𝟙_ P ⟶ d, F.map h = g ≫ F.map f by
    obtain ⟨h, hh⟩ := key _ (hloop d)
    exact ⟨h, hh.trans (comp_map_loop hF s φ hsφ d g)⟩
  intro f hf
  induction hf using AddSubmonoid.closure_induction with
  | mem f hf =>
    obtain ⟨a, b, rfl⟩ := hf
    obtain ⟨e, he⟩ := exists_unitEndMap_eq k hP hE hinv hF (ε F ≫ g ≫ F.map a ≫ η F)
    refine ⟨e ≫ b, ?_⟩
    have he' : F.map e = g ≫ F.map a := by
      have h := congrArg (fun t => η F ≫ t ≫ ε F) he
      simpa [unitEndMap] using h
    rw [F.map_comp, he', F.map_comp, Category.assoc]
  | zero => exact ⟨0, by rw [F.map_zero, F.map_zero, comp_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨h₁, e₁⟩ := hx
    obtain ⟨h₂, e₂⟩ := hy
    exact ⟨h₁ + h₂, by rw [F.map_add, F.map_add, Preadditive.comp_add, e₁, e₂]⟩

omit [MonoidalPreadditive P] [MonoidalLinear k P] [F.Additive] [F.Linear k] in
include hinv k in
/-- Every simple object of the target is a retract of a value. -/
theorem exists_retract_obj_of_simple (hF : IsCentreCompatible F) (S : E) [Simple S] :
    ∃ (d : P) (i : S ⟶ F.obj d) (p : F.obj d ⟶ S), i ≫ p = 𝟙 S := by
  let _ : RigidCategory P := IsMultitensor.rigidCategory k P
  let _ : RigidCategory E := IsMultitensor.rigidCategory k E
  have : HasKernels E := IsLocallyFinite.hasKernels k E
  obtain ⟨n, z, -, hsum, -⟩ := exists_fin_unitComponent k (C := E)
  have hid : 𝟙 S = ∑ i, ∑ j, unitLeftMul (z i).idem S ≫ unitRightMul (z j).idem S := by
    simp only [← Preadditive.comp_sum, ← unitRightMul_sum, ← Preadditive.sum_comp,
      ← unitLeftMul_sum, hsum]
    simp [unitLeftMul, unitRightMul]
  obtain ⟨a, b, ha, hb⟩ : ∃ a b : UnitComponent E,
      unitLeftMul a.idem S = 𝟙 S ∧ unitRightMul b.idem S = 𝟙 S := by
    obtain ⟨i, j, hij⟩ : ∃ i j, unitLeftMul (z i).idem S ≫ unitRightMul (z j).idem S ≠ 0 := by
      by_contra hall
      push Not at hall
      exact id_nonzero S (hid.trans (Finset.sum_eq_zero fun i _ =>
        Finset.sum_eq_zero fun j _ => hall i j))
    refine ⟨z i, z j, ?_, ?_⟩
    · refine (UnitComponent.eq_zero_or_eq_id_of_simple _ ?_).resolve_left fun h0 => hij ?_
      · rw [← unitLeftMul_comp, (z i).idem_comp_idem]
      · rw [h0, zero_comp]
    · refine (UnitComponent.eq_zero_or_eq_id_of_simple _ ?_).resolve_left fun h0 => hij ?_
      · rw [← unitRightMul_comp, (z j).idem_comp_idem]
      · rw [h0, comp_zero]
  obtain ⟨d, hd⟩ := exists_obj_unitMul_ne_zero k hinv a b
  let D : E := F.obj d
  let D' : E := F.obj (ᘁd : P)
  let p : D ⟶ D := unitLeftMul a.idem D ≫ unitRightMul b.idem D
  let m : 𝟙_ E ⟶ D' ⊗ D := η_ D' D ≫ D' ◁ p
  have hbm : b.idem ≫ m = m := by
    have h1 : m ≫ unitRightMul b.idem (D' ⊗ D) = m := by
      rw [unitRightMul_tensorObj]
      simp only [m, p, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, ← unitRightMul_comp,
        b.idem_comp_idem]
    rw [← unitRightMul_naturality, unitRightMul_tensorUnit] at h1
    exact h1
  obtain ⟨r, hr⟩ := exists_comp_eq_idem k b m hbm
    fun h => hd (eq_zero_of_coevaluation_whiskerLeft _ _ p h)
  -- `S` passes through the diagonal part of `S ⊗ D'`
  let K : E := S ⊗ D'
  let π : K ⟶ K := unitLeftMul a.idem K ≫ unitRightMul a.idem K
  have hππ : π ≫ π = π := by
    simp only [π, Category.assoc]
    rw [← unitLeftMul_naturality_assoc, ← Category.assoc, ← unitLeftMul_comp,
      ← unitRightMul_comp, a.idem_comp_idem]
  have : IsIdempotentComplete E := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  obtain ⟨V, ι, q, hιq, hqι⟩ := IsIdempotentComplete.idempotents_split K π hππ
  have hιπ : ι ≫ π = ι := by rw [← hqι, ← Category.assoc, hιq, Category.id_comp]
  have hl : unitLeftMul a.idem V = 𝟙 V := by
    have h1 : ι ≫ unitLeftMul a.idem K = ι := by
      conv_lhs => rw [← hιπ]
      simp only [π, Category.assoc]
      rw [← unitLeftMul_naturality, ← Category.assoc (unitLeftMul a.idem K), ← unitLeftMul_comp,
        a.idem_comp_idem]
      exact hιπ
    have h2 := unitLeftMul_naturality a.idem ι
    rw [h1] at h2
    calc unitLeftMul a.idem V = (unitLeftMul a.idem V ≫ ι) ≫ q := by
          rw [Category.assoc, hιq, Category.comp_id]
      _ = 𝟙 V := by rw [h2, hιq]
  have hr' : unitRightMul a.idem V = 𝟙 V := by
    have h1 : ι ≫ unitRightMul a.idem K = ι := by
      conv_lhs => rw [← hιπ]
      simp only [π, Category.assoc]
      rw [← unitRightMul_comp, a.idem_comp_idem]
      exact hιπ
    have h2 := unitRightMul_naturality a.idem ι
    rw [h1] at h2
    calc unitRightMul a.idem V = (unitRightMul a.idem V ≫ ι) ≫ q := by
          rw [Category.assoc, hιq, Category.comp_id]
      _ = 𝟙 V := by rw [h2, hιq]
  have hV : ∀ e : 𝟙_ E ⟶ 𝟙_ E, unitLeftMul e V = unitRightMul e V := by
    intro e
    obtain ⟨t, ht⟩ := Column.exists_comp_idem_eq_smul k a e
    rw [← Category.comp_id (unitLeftMul e V), ← hl, ← unitLeftMul_comp, ht,
      ← Category.comp_id (unitRightMul e V), ← hr', ← unitRightMul_comp, ht]
    have h1 : unitLeftMul (t • a.idem) V = t • unitLeftMul a.idem V := by simp [unitLeftMul]
    have h2 : unitRightMul (t • a.idem) V = t • unitRightMul a.idem V := by simp [unitRightMul]
    rw [h1, h2, hl, hr']
  obtain ⟨W, u, v, huv⟩ := MoritaCentre.exists_retract_forget_of_unitMul_eq k hV
  obtain ⟨Y, ⟨e⟩⟩ := hF.exists_iso W
  refine ⟨(forget P).obj Y ⊗ d,
    (ρ_ S).inv ≫ S ◁ m ≫ (α_ S D' D).inv ≫ (q ≫ u ≫ e.hom) ▷ D ≫ μ F _ d,
    δ F _ d ≫ (e.inv ≫ v ≫ ι) ▷ D ≫ (α_ S D' D).hom ≫ S ◁ r ≫ (ρ_ S).hom, ?_⟩
  have hπD : (S ◁ m ≫ (α_ S D' D).inv) ≫ π ▷ D = S ◁ m ≫ (α_ S D' D).inv := by
    have hmid : K ◁ unitLeftMul a.idem D = unitRightMul a.idem K ▷ D :=
      (unitRightMul_whiskerRight a.idem K D).symm
    have hleft : unitLeftMul a.idem K = 𝟙 K := by
      rw [unitLeftMul_tensorObj, ha, id_whiskerRight]
    have hp : p = p ≫ unitLeftMul a.idem D := by
      simp only [p, Category.assoc]
      rw [unitRightMul_naturality, ← Category.assoc, ← unitLeftMul_comp, a.idem_comp_idem]
    simp only [π, hleft, Category.id_comp]
    rw [← hmid]
    simp only [m, Category.assoc]
    conv_rhs => rw [hp]
    monoidal
  calc _ = (ρ_ S).inv ≫ ((S ◁ m ≫ (α_ S D' D).inv) ≫ (q ≫ ι) ▷ D) ≫ (α_ S D' D).hom ≫
        S ◁ r ≫ (ρ_ S).hom := by
        simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, ← comp_whiskerRight_assoc,
          Iso.hom_inv_id_assoc, reassoc_of% huv]
    _ = unitRightMul b.idem S := by
        rw [hqι, hπD]
        simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          hr]
        rfl
    _ = 𝟙 S := hb

include hP hE hinv k in
/-- **The criterion.** A linear monoidal functor between multifusion categories that is
compatible with the centres, with no non-trivial idempotent of the unit object commuting with
its values, is an equivalence. -/
theorem isEquivalence_of_isCentreCompatible (hF : IsCentreCompatible F) : F.IsEquivalence := by
  classical
  have : F.Faithful := faithful_of_connected k hP hE
  have : F.Full := full_of_isCentreCompatible k hP hE hinv hF
  have : IsIdempotentComplete P := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  have : HasFiniteBiproducts P := IsLocallyFinite.hasFiniteBiproducts k P
  have : F.EssSurj := by
    refine MoritaCentre.essSurj_of_retract F fun X => ?_
    obtain ⟨n, S, B, hS, ⟨hB⟩, ⟨e⟩⟩ := exists_bicone_simple k X
    have hret : ∀ j, ∃ (d : P) (i : S j ⟶ F.obj d) (p : F.obj d ⟶ S j), i ≫ p = 𝟙 _ := fun j => by
      have := hS j
      exact exists_retract_obj_of_simple k hinv hF (S j)
    choose d i p hip using hret
    refine ⟨⨁ d, e.hom ≫ ∑ j, B.π j ≫ i j ≫ F.map (biproduct.ι d j),
      (∑ j, F.map (biproduct.π d j) ≫ p j ≫ B.ι j) ≫ e.inv, ?_⟩
    have key : (∑ j, B.π j ≫ i j ≫ F.map (biproduct.ι d j)) ≫
        ∑ j, F.map (biproduct.π d j) ≫ p j ≫ B.ι j = 𝟙 B.pt := by
      rw [Preadditive.sum_comp, ← IsBilimit.total hB]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Preadditive.comp_sum, Finset.sum_eq_single j]
      · simp only [Category.assoc, ← F.map_comp_assoc, biproduct.ι_π_self, F.map_id,
          Category.id_comp, reassoc_of% hip j]
      · intro l _ hl
        simp only [Category.assoc, ← F.map_comp_assoc, biproduct.ι_π_ne _ (Ne.symm hl),
          F.map_zero, zero_comp, comp_zero]
      · exact fun h => absurd (Finset.mem_univ j) h
    rw [Category.assoc, reassoc_of% key, e.hom_inv_id]
  exact { }

end TensorCat.KongZheng
