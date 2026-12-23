import Canon.Bordism.Basic
import Canon.Lemmas.ReshetikhinTuraev.InvariantTransfer
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.TensorCat.ModularDeligneProduct

/-!
# The invariant of a Deligne product

A braided functor carries cut traces of closed braids to cut traces.  Applied to the product
functor of a Deligne product and to the projections of `C × D`, this shows that the invariant of
a closed braid coloured by pairs of simple objects is the product of the two invariants.  So the
value of every surgery presentation for a Deligne product of modular categories is the product
of the values for the factors, and so is the invariant of closed oriented 3-manifolds.

## Main results

* `ReshetikhinTuraev.cutTrace_map_prod`: cut traces along a functor of two variables that is
  braided for the product braiding.
* `ReshetikhinTuraev.braidClosureValue_eq_mul_of_isDeligneProduct`: the values of presentations.
* `ReshetikhinTuraev.exists_isInvariant_mul_of_isModularDeligneProduct`: the invariants.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Manifold ContDiff

universe w v v₁ v₂ u u₁ u₂ u₃

noncomputable section

namespace ReshetikhinTuraev

open TensorCat braidClosureValue Functor.LaxMonoidal Functor.OplaxMonoidal

section Functor

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [BraidedCategory A]
  {B : Type u₂} [Category.{v₂} B] [MonoidalCategory B] [BraidedCategory B]

/-- A braided functor carries a braid preceded by a tensor product of endomorphisms to the braid
preceded by the tensor product of their images. -/
theorem tensorPowMap_map_comp_rep (F : A ⥤ B) [F.Braided] (X : A) {n : ℕ}
    (b : Braid.BraidGroup n) (f : Fin n → (X ⟶ X)) :
    braidClosureValue.tensorPowMap n (fun a => F.map (f a)) ≫ (BraidRep.rep (F.obj X) n b).hom =
      (BraidRep.tensorPowIso F X n).hom ≫
        F.map (braidClosureValue.tensorPowMap n f ≫ (BraidRep.rep X n b).hom) ≫
          (BraidRep.tensorPowIso F X n).inv := by
  have h := tensorPowMap_comp_map F (𝟙 (F.obj X)) n f (fun a => F.map (f a)) fun a => by simp
  have h' := rep_hom_comp_map F (𝟙 (F.obj X)) n b
  simp only [BraidRep.tensorPowMap_id, Category.id_comp] at h h'
  rw [← Category.assoc (BraidRep.tensorPowIso F X n).hom, Iso.eq_comp_inv, Category.assoc, h',
    F.map_comp, ← Category.assoc, h, Category.assoc]

end Functor

section Product

variable {C : Type u₁} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E]

/-- The componentwise braiding of a product of braided categories. -/
@[instance_reducible]
private def prodBraiding : BraidedCategory (C × D) where
  braiding p q := (β_ p.1 q.1).prod (β_ p.2 q.2)
  braiding_naturality_right p _ _ f :=
    Prod.ext (BraidedCategory.braiding_naturality_right p.1 f.1)
      (BraidedCategory.braiding_naturality_right p.2 f.2)
  braiding_naturality_left f r :=
    Prod.ext (BraidedCategory.braiding_naturality_left f.1 r.1)
      (BraidedCategory.braiding_naturality_left f.2 r.2)
  hexagon_forward p q r :=
    Prod.ext (BraidedCategory.hexagon_forward p.1 q.1 r.1)
      (BraidedCategory.hexagon_forward p.2 q.2 r.2)
  hexagon_reverse p q r :=
    Prod.ext (BraidedCategory.hexagon_reverse p.1 q.1 r.1)
      (BraidedCategory.hexagon_reverse p.2 q.2 r.2)

attribute [local instance] prodBraiding prodFstMonoidal prodSndMonoidal

/-- A functor of two variables that is braided for the product braiding carries a pair of cut
traces of a closed braid to the cut trace of the images. -/
theorem cutTrace_map_prod (T : C × D ⥤ E) [T.Monoidal] (hb : IsProdBraided T)
    {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E} (hθ : IsProdTwist T θ θ' θE)
    {Z : C} {Z' : D} {n : ℕ} (w : List (Fin (n - 1) × Bool)) (p : Component w → (Z ⟶ Z))
    (q : Component w → (Z' ⟶ Z')) :
    cutTrace θE w (fun c => T.map (Prod.mkHom (p c) (q c))) =
      ε T ≫ T.map (Prod.mkHom (cutTrace θ w p) (cutTrace θ' w q)) ≫ η T := by
  let : T.Braided := { braided := fun a b => hb a.1 b.1 a.2 b.2 }
  let : (CategoryTheory.Prod.fst C D).Braided :=
    { braided := fun a b => (Category.id_comp _).trans (Category.comp_id _).symm }
  let : (CategoryTheory.Prod.snd C D).Braided :=
    { braided := fun a b => (Category.id_comp _).trans (Category.comp_id _).symm }
  let b := Braid.BraidGroup.mk n (FreeGroup.mk w)
  let f : Fin n → (((Z, Z') : C × D) ⟶ (Z, Z')) := fun a =>
    Prod.mkHom (p (Component.mk w a)) (q (Component.mk w a))
  let g := braidClosureValue.tensorPowMap n f ≫ (BraidRep.rep ((Z, Z') : C × D) n b).hom
  have hT : cutTrace θE w (fun c => T.map (Prod.mkHom (p c) (q c))) =
      ribbonTrace θE (T.map g) :=
    (congrArg (ribbonTrace θE) (tensorPowMap_map_comp_rep T ((Z, Z') : C × D) b f)).trans
      (ribbonTrace_conj θE (BraidRep.tensorPowIso T ((Z, Z') : C × D) n).symm _)
  have h₁ : cutTrace θ w p = ribbonTrace θ g.1 :=
    (congrArg (ribbonTrace θ) (tensorPowMap_map_comp_rep (CategoryTheory.Prod.fst C D)
      ((Z, Z') : C × D) b f)).trans (ribbonTrace_conj θ
        (BraidRep.tensorPowIso (CategoryTheory.Prod.fst C D) ((Z, Z') : C × D) n).symm _)
  have h₂ : cutTrace θ' w q = ribbonTrace θ' g.2 :=
    (congrArg (ribbonTrace θ') (tensorPowMap_map_comp_rep (CategoryTheory.Prod.snd C D)
      ((Z, Z') : C × D) b f)).trans (ribbonTrace_conj θ'
        (BraidRep.tensorPowIso (CategoryTheory.Prod.snd C D) ((Z, Z') : C × D) n).symm _)
  rw [hT, h₁, h₂]
  exact ribbonTrace_map_prod T hb θ θ' θE hθ g.1 g.2

end Product

section Values

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] [RightRigidCategory E]
  {T : C × D ⥤ E} [T.Monoidal] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}

/-- In a Deligne product the invariant of a closed braid coloured by pairs is the product of the
invariants of the two colourings. -/
theorem endScalar_colouredTrace_map_prod (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (hθ : IsProdTwist T θ θ' θE) (hC : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hD : Function.Bijective (algebraMap k (End (𝟙_ D)))) {I J : Type*} (V : I → C) (V' : J → D)
    [HasBiproduct V] [HasBiproduct V'] [HasBiproduct fun p : I × J => T.obj (V p.1, V' p.2)]
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) (col : Component w → I × J) :
    endScalar k (colouredTrace θE (fun p : I × J => T.obj (V p.1, V' p.2)) w col) =
      endScalar k (colouredTrace θ V w fun c => (col c).1) *
        endScalar k (colouredTrace θ' V' w fun c => (col c).2) := by
  have hne : 𝟙 (𝟙_ E) ≠ 0 := by
    intro h0
    have h1 : 𝟙 (T.obj (𝟙_ (C × D))) = 0 := by
      rw [← Functor.Monoidal.η_ε T, ← Category.id_comp (ε T), h0, zero_comp, comp_zero]
    exact hT.id_ne_zero (id_ne_zero_of_bijective_algebraMap hC)
      (id_ne_zero_of_bijective_algebraMap hD) h1
  have hcut : colouredTrace θE (fun p : I × J => T.obj (V p.1, V' p.2)) w col =
      cutTrace θE w fun c => T.map (Prod.mkHom (biproduct.π V (col c).1 ≫ biproduct.ι V (col c).1)
        (biproduct.π V' (col c).2 ≫ biproduct.ι V' (col c).2)) := by
    rw [colouredTrace_eq_cutTrace,
      cutTrace_congr_retract θE w (fun c => T.obj (V (col c).1, V' (col c).2)) _ _
        (fun c => biproduct.ι_π_self (fun p : I × J => T.obj (V p.1, V' p.2)) (col c))
        (fun c => T.map (Prod.mkHom (biproduct.ι V (col c).1) (biproduct.ι V' (col c).2)))
        (fun c => T.map (Prod.mkHom (biproduct.π V (col c).1) (biproduct.π V' (col c).2)))
        fun c => by
          rw [← T.map_comp, ← T.map_id]
          exact congrArg T.map (Prod.ext (biproduct.ι_π_self _ _) (biproduct.ι_π_self _ _))]
    exact congrArg _ (funext fun c => (T.map_comp _ _).symm)
  rw [hcut, cutTrace_map_prod T hb hθ, ← colouredTrace_eq_cutTrace, ← colouredTrace_eq_cutTrace]
  set x := colouredTrace θ V w fun c => (col c).1
  set y := colouredTrace θ' V' w fun c => (col c).2
  conv_lhs => rw [← endScalar_smul_id_eq hC x, ← endScalar_smul_id_eq hD y]
  rw [hT.map_smul_id_smul_id, Linear.smul_comp, Linear.comp_smul]
  refine (congrArg (endScalar k) (congrArg (_ • ·) ?_)).trans (endScalar_smul_id k hne _)
  exact (congrArg (ε T ≫ ·) (Category.id_comp (η T))).trans (Functor.Monoidal.ε_η T)

/-- In a Deligne product the normalised sum over the colourings by pairs of members of two
families is the product of the normalised sums of the families. -/
theorem ofFamily_map_prod (hT : IsDeligneProduct k T) (hb : IsProdBraided T)
    (hθ : IsProdTwist T θ θ' θE) (hC : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hD : Function.Bijective (algebraMap k (End (𝟙_ D)))) {I J : Type*} [Fintype I] [Fintype J]
    (V : I → C) (V' : J → D) (hV : ∀ i, Function.Bijective (algebraMap k (End (V i))))
    (hV' : ∀ j, Function.Bijective (algebraMap k (End (V' j))))
    [HasBiproduct V] [HasBiproduct V'] [HasBiproduct fun p : I × J => T.obj (V p.1, V' p.2)]
    (d d' : k) {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    ofFamily k θE (fun p : I × J => T.obj (V p.1, V' p.2)) (d * d') w =
      ofFamily k θ V d w * ofFamily k θ' V' d' w := by
  have hdim := fun (i : I) (j : J) => ribbonScalarDim_map_prod hT hb hθ hC hD (V i) (V' j)
  have hg : gaussSumInv k θE (fun p : I × J => T.obj (V p.1, V' p.2)) =
      gaussSumInv k θ V * gaussSumInv k θ' V' := by
    rw [gaussSumInv, gaussSumInv, gaussSumInv, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [twistScalar_map_prod hT hθ (hV i) (hV' j), hdim, mul_inv, mul_pow]
    ring
  have hK : kirbySum k θE (fun p : I × J => T.obj (V p.1, V' p.2)) w =
      kirbySum k θ V w * kirbySum k θ' V' w := by
    rw [kirbySum, kirbySum, kirbySum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ fun col => ?_
    simp only [endScalar_colouredTrace_map_prod hT hb hθ hC hD V V' w col, hdim,
      Finset.prod_mul_distrib]
    exact mul_mul_mul_comm _ _ _ _
  rw [ofFamily, ofFamily, ofFamily, hg, hK, mul_zpow, mul_zpow]
  ring

variable [IsAlgClosed k] [HasFiniteBiproducts C] [HasFiniteBiproducts D] [HasFiniteBiproducts E]
  [IsFusion k C] [IsFusion k D]

/-- The value of a surgery presentation for a Deligne product of braided fusion categories is
the product of the values for the factors. -/
theorem braidClosureValue_eq_mul_of_isDeligneProduct (hT : IsDeligneProduct k T)
    (hb : IsProdBraided T) (hθ : IsProdTwist T θ θ' θE) [Fintype (SimpleClass C)]
    [Fintype (SimpleClass D)] [Fintype (SimpleClass E)] (d d' : k) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    braidClosureValue k θE (d * d') w =
      braidClosureValue k θ d w * braidClosureValue k θ' d' w := by
  have := IsLocallyFinite.hasKernels k C
  have := IsLocallyFinite.hasKernels k D
  let S : SimpleClass C × SimpleClass D → E := fun p => T.obj (p.1.out, p.2.out)
  have hS : ∀ p, Simple (S p) := fun p => hT.simple_obj inferInstance inferInstance
  have hne : ∀ p, 𝟙 (S p) ≠ 0 := fun p => hT.id_ne_zero (id_nonzero _) (id_nonzero _)
  have o : HomOrthogonal S :=
    hT.homOrthogonal SimpleClass.homOrthogonal_out SimpleClass.homOrthogonal_out
  let f : SimpleClass C × SimpleClass D → SimpleClass E := fun p =>
    @SimpleClass.mk E _ _ (S p) (hS p)
  have hinj : Function.Injective f := fun p q hpq => by
    have := hS p
    have := hS q
    obtain ⟨e⟩ := (SimpleClass.mk_eq_mk_iff _ _).1 hpq
    by_contra h
    exact (Semisimple.isEmpty_iso_of_homOrthogonal o h (hne p)).false e
  have hsurj : Function.Surjective f := fun a => by
    obtain ⟨X, Y, hX, hY, ⟨e⟩⟩ := (hT.simple_iff_exists_iso_obj a.out).1 inferInstance
    obtain ⟨a₁, ⟨e₁⟩⟩ := SimpleClass.exists_nonempty_iso_out X hX
    obtain ⟨a₂, ⟨e₂⟩⟩ := SimpleClass.exists_nonempty_iso_out Y hY
    have := hS (a₁, a₂)
    refine ⟨(a₁, a₂), ?_⟩
    rw [← SimpleClass.mk_out a]
    exact (SimpleClass.mk_eq_mk_iff _ _).2 ⟨T.mapIso (e₁.prod e₂).symm ≪≫ e.symm⟩
  let σ := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have hV : braidClosureValue k θE (d * d') w = ofFamily k θE S (d * d') w :=
    (ofFamily_congr θE σ S (fun a : SimpleClass E => a.out) (fun p =>
      (@SimpleClass.nonempty_out_mk_iso E _ _ (S p) (hS p)).some.symm) _ w).symm
  rw [hV, braidClosureValue, braidClosureValue]
  exact ofFamily_map_prod hT hb hθ IsFusion.unit_end IsFusion.unit_end _ _
    (fun a => IsLocallyFinite.bijective_algebraMap_end k a.out)
    (fun a => IsLocallyFinite.bijective_algebraMap_end k a.out) d d' w

end Values

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] [MonoidalPreadditive E] [MonoidalLinear k E] [RightRigidCategory E]
  [HasFiniteBiproducts E]

/-- An invariant for the first factor of a Deligne product of modular categories comes with an
invariant for the second factor, and their product is an invariant for the product. -/
theorem exists_isInvariant_mul_of_isModularDeligneProduct (T : C × D ⥤ E) [T.Monoidal]
    {θC : 𝟭 C ≅ 𝟭 C} {θD : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E} (hE : TensorCat.IsModular k θE)
    (h : IsModularDeligneProduct k T θC θD θE) {DC DD : k}
    (hDD : DD ^ 2 = premodularDim k θD) {M : BordismB.ClosedOrientedManifold 3} {zC : k}
    (hzC : IsInvariant k θC DC M.carrier M.orientation zC) :
    ∃ zD, IsInvariant k θD DD M.carrier M.orientation zD ∧
      IsInvariant k θE (DC * DD) M.carrier M.orientation (zC * zD) := by
  obtain ⟨hmodC, hmodD, hT, hb, hθ⟩ := h
  have := hmodC.1.1
  have := hmodD.1.1
  have := hE.1.1
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := IsLocallyFinite.hasFiniteBiproducts k D
  obtain ⟨hfinD, -⟩ := hmodD.2
  obtain ⟨hfinE, -⟩ := hE.2
  let : Fintype (SimpleClass D) := Fintype.ofFinite _
  let : Fintype (SimpleClass E) := Fintype.ofFinite _
  obtain ⟨-, hDC, h3, hcpt, τ, hτ, rfl⟩ := hzC
  choose U hU n w hw hFC hbC hτw using hτ
  have : DiscreteTopology (ConnectedComponents M.carrier) :=
    discreteTopology_iff_isOpen_singleton.2 fun c =>
      ConnectedComponents.isQuotientMap_coe.isOpen_preimage.1 (hU c ▸ (U c).isOpen)
  have : Finite (ConnectedComponents M.carrier) := finite_of_compact_of_discrete
  let τD : ConnectedComponents M.carrier → k := fun c => braidClosureValue k θD DD (w c)
  refine ⟨∏ᶠ c, τD c, ⟨⟨hmodD, fun X => (isSimpleObject_iff_simple_of_isSemisimple k X).2⟩, hDD,
      h3, hcpt, τD, fun c => ⟨U c, hU c, n c, w c, hw c, inferInstance, inferInstance, rfl⟩, rfl⟩,
    ⟨hE, fun X => (isSimpleObject_iff_simple_of_isSemisimple k X).2⟩, ?_, h3, hcpt,
    fun c => τ c * τD c, fun c => ⟨U c, hU c, n c, w c, hw c, inferInstance, inferInstance, ?_⟩,
    (finprod_mul_distrib (Set.toFinite _) (Set.toFinite _)).symm⟩
  · rw [mul_pow, hDC, hDD, premodularDim_eq_mul_of_isDeligneProduct hmodC.1 hmodD.1 hE.1 hT hb hθ]
  · let : Fintype (SimpleClass C) := hFC c
    dsimp only
    rw [hτw c]
    exact (braidClosureValue_eq_mul_of_isDeligneProduct hT hb hθ DC DD (w c)).symm

end ReshetikhinTuraev

end
