import Canon.Lemmas.ModularExtension.ToricBoson
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.DeligneGaussSum
import Canon.Lemmas.TensorCat.LocalModule.FreeBoson
import Canon.Lemmas.TensorCat.LocalModule.FreeMonodromy
import Canon.ModularExtension.Product

/-!
# Bosons of a diagonal condensation that centralize the base

Let `Z`, with `j : B ⥤ Z`, be the diagonal condensation of `ι : B ⥤ M` and `ι' : sVec ⥤ K`
along an object `ψ` of `B`.  A pair of objects `x` of `M` and `y` of `K` with `x ⊗ x ≅ 𝟙` and
`y ⊗ y ≅ 𝟙`, whose self-braidings are scalars with product `1` and whose double braidings
with `ι ψ` and with `ι' f` are scalars with product `1`, gives a free local module over the
condensed algebra, hence an object `Y` of `Z` with `Y ⊗ Y ≅ 𝟙` and trivial self-braiding.
Here it is shown that `Y` centralizes the image under `j` of every object `b` of `B` for
which `x` centralizes `ι b`: that image is the free module on `ι b ⊠ 𝟙`, and the double
braidings of free modules are those of their generators.

## Main results

* `TensorCat.LocalMod.exists_boson_centralize`: the free local module `Y` on an object `X`
  that centralizes the algebra, with `X ⊗ X ≅ 𝟙` and trivial self-braiding, has tensor square
  the unit local module and trivial self-braiding, and centralizes the local modules whose
  underlying objects centralize `X`.
* `TensorCat.IsDiagonalCondensation.exists_boson_centralize`: the object `Y` of the
  condensation, which centralizes `j b` when `x` centralizes `ι b`.
* `TensorCat.VecG.nonempty_iso_unit_of_centralize`: in a category of graded vector spaces,
  an object `X` with `X ⊗ X ≅ 𝟙` and trivial self-braiding that centralizes the lines with
  degrees in a set `S` is the unit object, when `1` is the only degree `g` with `c g g = 1`
  that pairs trivially with `S`.
-/

universe u u₁ u₂ u₃ v

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

section Free

variable {P : Type u} [Category.{0} P] [Preadditive P] [MonoidalCategory P] [BraidedCategory P]
  [MonoidalPreadditive P] [HasCoequalizers P]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A : P} [MonObj A] [IsCommMonObj A]

/-- The free local module on an invertible boson, with the local modules that it centralizes:
if the object `X` centralizes the commutative algebra `A`, `X ⊗ X ≅ 𝟙`, the braiding of `X`
with itself is the identity and no non-zero morphism goes from `X` to `A`, then the free
module `Y = X ⊗ A` has tensor square the unit local module, is not isomorphic to it when it
is not zero, has identity braiding with itself, and centralizes every local module whose
underlying object centralizes `X`. -/
theorem LocalMod.exists_boson_centralize (hA : 𝟙 (𝟙_ (LocalMod A)) ≠ 0) (X : P)
    (hX : Centralize X A) (e : X ⊗ X ≅ 𝟙_ P) (hβ : (β_ X X).hom = 𝟙 (X ⊗ X))
    (h0 : ∀ g : X ⟶ A, g = 0) :
    ∃ Y : LocalMod A, Nonempty (Y ⊗ Y ≅ 𝟙_ (LocalMod A)) ∧ IsEmpty (Y ≅ 𝟙_ (LocalMod A)) ∧
      (β_ Y Y).hom = 𝟙 (Y ⊗ Y) ∧ ∀ N : LocalMod A, Centralize X N.X → Centralize Y N := by
  let Q : ObjectProperty P := fun Y => Y = A
  let G : (centralizer Q).FullSubcategory ⥤ P := (centralizer Q).ι
  have hG : ∀ d, Centralize (G.obj d) A := fun d => d.property A rfl
  let d : (centralizer Q).FullSubcategory := ⟨X, fun Y hY => by rw [show Y = A from hY]; exact hX⟩
  let ed : d ⊗ d ≅ 𝟙_ (centralizer Q).FullSubcategory :=
    (centralizer Q).fullyFaithfulι.preimageIso e
  refine ⟨(LocalMod.freeFunctor G hG).obj d,
    ⟨Functor.Monoidal.μIso (LocalMod.freeFunctor G hG) d d ≪≫
      (LocalMod.freeFunctor G hG).mapIso ed ≪≫
      (Functor.Monoidal.εIso (LocalMod.freeFunctor G hG)).symm⟩, ⟨fun i => hA ?_⟩, ?_,
    fun N hN => (LocalMod.centralize_free_iff (hG d) N).2 hN⟩
  · have hi : i.hom = 0 := LocalMod.freeFunctor_hom_ext G hG (by
      have h1 : LocalMod.freeFunctorGen G hG d ≫ i.hom.1 = 0 := h0 _
      rw [h1]
      exact comp_zero.symm)
    rw [← i.inv_hom_id, hi, comp_zero]
  · have hd : (β_ d d).hom = 𝟙 (d ⊗ d) := (centralizer Q).ι.map_injective hβ
    have hb := Functor.Braided.braided (F := LocalMod.freeFunctor G hG) d d
    rw [hd, CategoryTheory.Functor.map_id, Category.comp_id] at hb
    calc (β_ ((LocalMod.freeFunctor G hG).obj d) ((LocalMod.freeFunctor G hG).obj d)).hom
        = (β_ ((LocalMod.freeFunctor G hG).obj d) ((LocalMod.freeFunctor G hG).obj d)).hom ≫
            Functor.LaxMonoidal.μ (LocalMod.freeFunctor G hG) d d ≫
            Functor.OplaxMonoidal.δ (LocalMod.freeFunctor G hG) d d := by
          rw [Functor.Monoidal.μ_δ, Category.comp_id]
      _ = Functor.LaxMonoidal.μ (LocalMod.freeFunctor G hG) d d ≫
            Functor.OplaxMonoidal.δ (LocalMod.freeFunctor G hG) d d := by
          rw [← Category.assoc, ← hb]
      _ = 𝟙 _ := Functor.Monoidal.μ_δ _ _ _

end Free

section Condensation

variable {B : Type u} [Category.{0} B] [MonoidalCategory B]
  {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {K : Type u₂} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]
  {Z : Type u₃} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]

/-- A diagonal condensation contains the bosons of the Deligne product that are compatible
with the diagonal object, and they centralize what their first components centralize.  Let
`x` and `y` be objects of the two factors `M` and `K` with `x ⊗ x ≅ 𝟙` and `y ⊗ y ≅ 𝟙`, whose
braidings with themselves are scalars with product `1`, and whose double braidings with `ι ψ`
and with `ι' f` are scalars with product `1`.  If no non-zero morphism goes from `(x, y)` to
the pair of unit objects, nor to the pair `(ι ψ, ι' f)`, then the condensation `Z` has an
object `Y` with `Y ⊗ Y ≅ 𝟙`, not isomorphic to the unit object, whose braiding with itself is
the identity, and which centralizes `j b` for every object `b` of `B` such that `x`
centralizes `ι b`: the image of the free local module on `T (x, y)`. -/
theorem IsDiagonalCondensation.exists_boson_centralize {ι : B ⥤ M} [ι.Monoidal]
    {ι' : SVec.1 ⥤ K} {j : B ⥤ Z} [j.Monoidal] {ψ : B} (h : IsDiagonalCondensation ι ι' j ψ)
    (x : M) (y : K) (ex : x ⊗ x ≅ 𝟙_ M) (ey : y ⊗ y ≅ 𝟙_ K) {a a' c c' : ℂ}
    (hx : (β_ x x).hom = a • 𝟙 (x ⊗ x)) (hy : (β_ y y).hom = a' • 𝟙 (y ⊗ y))
    (haa' : a * a' = 1)
    (hxψ : (β_ x (ι.obj ψ)).hom ≫ (β_ (ι.obj ψ) x).hom = c • 𝟙 (x ⊗ ι.obj ψ))
    (hyf : (β_ y (ι'.obj SVec.fermion)).hom ≫ (β_ (ι'.obj SVec.fermion) y).hom =
      c' • 𝟙 (y ⊗ ι'.obj SVec.fermion))
    (hcc' : c * c' = 1)
    (h₁ : (∀ g : x ⟶ 𝟙_ M, g = 0) ∨ ∀ g : y ⟶ 𝟙_ K, g = 0)
    (h₂ : (∀ g : x ⟶ ι.obj ψ, g = 0) ∨ ∀ g : y ⟶ ι'.obj SVec.fermion, g = 0) :
    ∃ Y : Z, Nonempty (Y ⊗ Y ≅ 𝟙_ Z) ∧ IsEmpty (Y ≅ 𝟙_ Z) ∧ (β_ Y Y).hom = 𝟙 (Y ⊗ Y) ∧
      ∀ b : B, Centralize x (ι.obj b) → Centralize Y (j.obj b) := by
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hT', A, _, _, hA,
    ⟨b, i, ⟨hb⟩, -, -⟩, H, _, _, -, -, u, -, hu⟩ := h
  -- the unit local module is not zero
  have hA0 : 𝟙 (𝟙_ (LocalMod A)) ≠ 0 := fun h2 => by
    have h3 : 𝟙 A = 0 := congrArg (LocalMod.forget A).map h2
    have h4 : Subsingleton (𝟙_ P ⟶ A) :=
      ⟨fun f g => by rw [← Category.comp_id f, ← Category.comp_id g, h3, comp_zero, comp_zero]⟩
    have h5 := hA.2.2
    rw [Module.finrank_zero_of_subsingleton] at h5
    exact zero_ne_one h5
  -- the object `T (x, y)` squares to the unit
  let e : T.obj (x, y) ⊗ T.obj (x, y) ≅ 𝟙_ P :=
    Functor.Monoidal.μIso T _ _ ≪≫ T.mapIso (Iso.prod ex ey) ≪≫ (Functor.Monoidal.εIso T).symm
  -- its braiding with itself is the identity
  have hβ : (β_ (T.obj (x, y)) (T.obj (x, y))).hom = 𝟙 _ := by
    have h1 := hT' x x y y
    rw [hx, hy, hT.map_smul_id_smul_id, haa', one_smul] at h1
    rw [← cancel_mono (Functor.LaxMonoidal.μ T (x, y) (x, y)), Category.id_comp, ← h1]
    exact Category.comp_id _
  -- it centralizes the diagonal object
  have hXW : Centralize (T.obj (x, y)) (T.obj (ι.obj ψ, ι'.obj SVec.fermion)) := by
    have h1 := hT.doubleBraiding_eq_smul hT' hxψ hyf
    rw [hcc', one_smul] at h1
    exact h1
  -- so it centralizes the condensed algebra
  have hXA : Centralize (T.obj (x, y)) A := by
    have hpt : Centralize b.toBicone.pt (T.obj (x, y)) :=
      Centralize.of_isBilimit (b.toBiconeIsBilimit.symm hb) (fun j => by
        rcases j with _ | _
        · exact centralize_unit_left _
        · exact hXW.symm)
    exact Centralize.of_iso_right i.symm hpt.symm
  -- no non-zero morphism goes from it to the condensed algebra
  have h0 : ∀ g : T.obj (x, y) ⟶ A, g = 0 := by
    intro g
    have hz : ∀ q : T.obj (x, y) ⟶ T.obj (𝟙_ M, 𝟙_ K), q = 0 :=
      h₁.elim (fun h => hT.eq_zero_of_left h) (fun h => hT.eq_zero_of_right h)
    have hfst : (g ≫ i.hom) ≫ b.fst = 0 := by
      rw [← cancel_mono (Functor.LaxMonoidal.ε T), zero_comp]
      exact hz _
    have hsnd : (g ≫ i.hom) ≫ b.snd = 0 :=
      h₂.elim (fun h => hT.eq_zero_of_left h _) (fun h => hT.eq_zero_of_right h _)
    have h1 : g ≫ i.hom = 0 := by
      rw [← Category.comp_id (g ≫ i.hom), ← IsBilimit.binary_total hb, Preadditive.comp_add,
        ← Category.assoc, ← Category.assoc, hfst, hsnd, zero_comp, zero_comp, add_zero]
    rw [← Category.comp_id g, ← i.hom_inv_id, ← Category.assoc, h1, zero_comp]
  obtain ⟨Y', ⟨t⟩, h2', h3', h4'⟩ :=
    LocalMod.exists_boson_centralize hA0 (T.obj (x, y)) hXA e hβ h0
  -- the preimage of the free module under the equivalence
  let c₀ : H.obj (H.objPreimage Y') ≅ Y' := H.objObjPreimageIso Y'
  refine ⟨H.objPreimage Y', ⟨H.preimageIso ((Functor.Monoidal.μIso H _ _).symm ≪≫
    (c₀ ⊗ᵢ c₀) ≪≫ t ≪≫ Functor.Monoidal.εIso H)⟩, ⟨fun i => h2'.false
      (c₀.symm ≪≫ H.mapIso i ≪≫ (Functor.Monoidal.εIso H).symm)⟩, H.map_injective ?_,
    fun b₀ hb₀ => Centralize.of_map H (Centralize.of_iso_left c₀.symm (h4' _ ?_))⟩
  · have hb' : (β_ (H.obj (H.objPreimage Y')) (H.obj (H.objPreimage Y'))).hom = 𝟙 _ := by
      have hn := BraidedCategory.braiding_naturality c₀.hom c₀.hom
      rw [h3', Category.comp_id] at hn
      rw [← cancel_mono (c₀.hom ⊗ₘ c₀.hom), Category.id_comp]
      exact hn.symm
    rw [← cancel_epi (Functor.LaxMonoidal.μ H (H.objPreimage Y') (H.objPreimage Y')),
      Functor.Braided.braided (F := H), hb', Category.id_comp, CategoryTheory.Functor.map_id,
      Category.comp_id]
  · -- the double braiding of `T (x, y)` with the generators `T (ι b₀, 𝟙)` of `H (j b₀)`
    have hxb : (β_ x (ι.obj b₀)).hom ≫ (β_ (ι.obj b₀) x).hom = (1 : ℂ) • 𝟙 (x ⊗ ι.obj b₀) := by
      rw [one_smul]
      exact hb₀
    have hy1 : (β_ y (𝟙_ K)).hom ≫ (β_ (𝟙_ K) y).hom = (1 : ℂ) • 𝟙 (y ⊗ 𝟙_ K) := by
      rw [one_smul]
      exact centralize_unit_right y
    have h5 := hT.doubleBraiding_eq_smul hT' hxb hy1
    have h6 := LocalMod.doubleBraiding_gen_eq_smul hXA h5 ((j ⋙ H).obj b₀) (u.app b₀) (hu b₀)
    rw [mul_one, one_smul] at h6
    exact h6

end Condensation

namespace VecG

open groupCohomology

variable {k : Type u} [Field k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- In the category of `G`-graded vector spaces, let `S` be a set of degrees such that `1` is
the only degree `g` with braiding scalar `c g g = 1` whose double braiding scalars with the
elements of `S` are `1`.  Then an object `X` with `X ⊗ X` isomorphic to the unit object and
with trivial self-braiding that centralizes the lines `δ_s`, `s ∈ S`, is isomorphic to the
unit object. -/
theorem nonempty_iso_unit_of_centralize (S : Set G)
    (hζ : ∀ g : G, ζ.1.2 g g = 1 → (∀ s ∈ S, ζ.1.2 g s * ζ.1.2 s g = 1) → g = 1)
    (X : VecG k (mulAbelianCocycles₃.toCocycle ζ)) (e : X ⊗ X ≅ 𝟙_ _)
    (h : (β_ X X).hom = 𝟙 (X ⊗ X))
    (hS : ∀ s ∈ S, Centralize X (single k (mulAbelianCocycles₃.toCocycle ζ) s)) :
    Nonempty (X ≅ 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ))) := by
  have hs := subsingleton_of_braiding_self_eq_id X h
  obtain ⟨⟨i, -⟩, -⟩ := exists_deg_eq_of_iso e PUnit.unit
  have hi : X.deg i = 1 := hζ _ (braid_self_eq_one_of_braiding_self_eq_id X h i)
    fun s hs => (centralize_iff X _).1 (hS s hs) i PUnit.unit
  refine ⟨monoIso (Y := 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)))
    ⟨fun _ => PUnit.unit, fun _ => i, fun j => Subsingleton.elim _ _, fun _ => rfl⟩
    (fun j => ?_) fun _ => 1⟩
  rw [Subsingleton.elim j i, hi]
  rfl

end VecG

end TensorCat
