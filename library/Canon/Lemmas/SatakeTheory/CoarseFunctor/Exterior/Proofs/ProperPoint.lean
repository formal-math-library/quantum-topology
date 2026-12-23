import Canon.Lemmas.CategoryTheory.Triangulated.LeftAdjointDescent
import Canon.Lemmas.DerivedGeometry.IndProper.Proofs.AdjointableOfRightAdjoint
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PushforwardSwap

/-!
# Perfect maps that push dualisable sheaves to dualisable ones are left adjointable

Let `f : X ⟶ Y` be a map of perfect stacks along which pushforward carries sheaves with a dual to
such sheaves.  Then `f` is universally left adjointable: over every base the tensor products of
sheaves pulled back from the base with dualisable sheaves on `X` generate, and on these the left
adjoint of pullback is the tensor product with the dual of a pushforward.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10;
Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3, 2.2.

## Main results

* `SatakeTheory.CoarseFunctor.isRightAdjoint_colourPullback_fst`: over a left fibration.
* `SatakeTheory.CoarseFunctor.isUniversallyLeftAdjointable_of_dualisable`: over every base.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory
open MonoidalCategory
open LanglandsSpectral hiding colourPullback isSymmetricMonoidalFunctor_pullback

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Monoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C} (adj : F ⊣ G) {B : D}

/-- A monoidal functor followed by a tensor product and its right adjoint has a left adjoint, if the
projection formula holds and the value of the right adjoint has a dual. -/
theorem isRightAdjoint_comp_tensorRight_comp (h : ∀ X, IsIso (adj.projectionMap X B))
    (hB : ∃ V, Nonempty (ExactPairing V (G.obj B))) : (F ⋙ tensorRight B ⋙ G).IsRightAdjoint := by
  obtain ⟨V, ⟨_⟩⟩ := hB
  have := (tensorRightAdjunction V (G.obj B)).isRightAdjoint
  exact Functor.isRightAdjoint_of_iso (F := tensorRight (G.obj B))
    (NatIso.ofComponents (fun X => asIso (adj.projectionMap X B))
      fun {X X'} g => adj.projectionMap_naturality_left g B)

end Monoidal

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  (hq : IsCoCartesianFamily (moduleFamilyProj k)) {X Y Z : Prestack k} (f : X ⟶ Y)
  (hX : IsPerfectArtinStack X) (hY : IsPerfectArtinStack Y)
  (hf : ∀ {Γ} (_ : colourPullback hq f ⊣ Γ) (b b'), Nonempty (ExactPairing b b') →
    ∃ V, Nonempty (ExactPairing V (Γ.obj b')))

omit [SSet.Quasicategory (DGAlgebra k)] in
/-- Pullback of sheaves has a left adjoint when its monoidal form has one. -/
theorem isRightAdjoint_sheafPullback (φ : X ⟶ Y)
    (h : (LanglandsSpectral.colourPullback φ).IsRightAdjoint) :
    (sheafPullback φ).IsRightAdjoint := by
  have : (toSheafColours X).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor X)
  have : (toSheafColours Y).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y)
  have : (sheafPullback φ ⋙ toSheafColours X).IsRightAdjoint :=
    Functor.isRightAdjoint_of_iso (F := toSheafColours Y ⋙ LanglandsSpectral.colourPullback φ)
      (underlyingToColoursIso (LanglandsSpectral.isSymmetricMonoidalFunctor_pullback φ))
  exact (Functor.isRightAdjoint_comp_iff_left _ (toSheafColours X)).1 this

/-- Pushforward along a map, through its path replacement. -/
theorem nonempty_adjunction_of_pathReplacement {R}
    (adj : colourPullback hq (pathReplacement.proj f) ⊣ R) :
    Nonempty (colourPullback hq f ⊣ colourPullback hq (fibreProduct.snd (𝟙 Y) f) ⋙ R) := by
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have := quasicategory_moduleFamily k
  have : (colourPullback hq (fibreProduct.snd (𝟙 Y) f)).IsEquivalence :=
    isEquivalence_colourMap (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.snd (𝟙 Y) f))
      (pathReplacement.isEquivalence_underlyingPullback_snd f)
  obtain ⟨i, -⟩ := exists_colourPullback_id (pathReplacement.incl_snd f)
  let S := (colourPullback hq (fibreProduct.snd (𝟙 Y) f)).asEquivalence
  let e : S.inverse ≅ colourPullback hq (pathReplacement.incl f) :=
    (Functor.rightUnitor _).symm ≪≫ (Iso.isoInverseComp (G := S) i).symm
  exact ⟨(adj.comp (S.symm.toAdjunction.ofNatIsoLeft e)).ofNatIsoLeft
    (colourMapComp _ _ (isSymmetricMonoidalFunctor_pullback hq f)
      ((pullback_comp _ _).symm.trans (congrArg Prestack.pullback (pathReplacement.incl_proj f))))⟩

include hX hY hf in
/-- **Pullback along a base change of `f` to a left fibration has a left adjoint** when pushforward
along `f` carries objects with a dual to such objects. -/
theorem isRightAdjoint_colourPullback_fst (π : Z ⟶ Y) (hπl : leftFibrations (dgPointsMap π)) :
    (colourPullback hq (fibreProduct.fst π f)).IsRightAdjoint := by
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have := quasicategory_moduleFamily k
  have hsm := fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => isSymmetricMonoidal_modProj R
  have hpres := exists_isPresentable_moduleCategory (k := k)
  have hst := fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => isStableCategory_moduleCategory R
  have hmod := fun (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (K : SSet.{u + 1})
    (hK : ∀ m, Small.{u} (K.obj m)) => isCompatibleWithColimitsOfShape_modProj R K hK
  have hadj := exists_adjunction_baseChange (k := k)
  let D := fun V : Prestack k => qcohMonoidal hq V
  have hS : ∀ V, SSet.IsStableCategory (underlyingSSet (D V)) := isStableCategory_qcoh
  have hco : ∀ V, SSet.IsCocomplete.{u} (underlyingSSet (D V)) := isCocomplete_qcoh
  have hT : ∀ V T, (D V).IsTensorProduct T → PreservesColimitsInEachVariable.{u} T :=
    fun V _ hT => preservesColimitsInEachVariable_qcoh_of_field hq V hT
  have := fun V => (hS V).quasicategory
  let P := fibreProduct π f
  -- triangulated structures
  obtain ⟨_, _, _, _, _, φZ, tZ, dZ⟩ :=
    InfinityFoundations.exists_isTriangulated_hoFunctor (underlyingSSet (D Z)) (hS Z)
  obtain ⟨_, _, _, _, _, φP, tP, dP⟩ :=
    InfinityFoundations.exists_isTriangulated_hoFunctor (underlyingSSet (D P)) (hS P)
  obtain ⟨_, _, _, _, _, _, _, LZ, _, hLZ, _, -, _, -, -⟩ :=
    exists_triangulated_monoidal_of_cocomplete (hco Z) (hT Z) (hS Z).exists_zero φZ dZ
  obtain ⟨_, _, _, _, _, _, _, LP, _, hLP, _, hXP, _, hJP, htri⟩ :=
    exists_triangulated_monoidal_of_cocomplete (hco P) (hT P) (hS P).exists_zero φP dP
  have := hXP
  have := hJP
  have := htri tP
  obtain ⟨_, _, _⟩ := exists_isTriangulated_colourMap LZ hLZ LP hLP
    (isSymmetricMonoidalFunctor_pullback hq (fibreProduct.fst π f)) φZ dZ φP dP
    (hS Z).exists_zero (hS P).exists_zero (hco Z)
    (preservesSmallColimits_underlyingPullback_field _)
  -- the two pushforwards
  obtain ⟨⟨Gp, ⟨adjp⟩⟩, -⟩ := pathReplacement.exists_pushforward_proj hq hsm hpres hst hmod hadj
    f hX hY
  obtain ⟨G', adjG', hG'⟩ := exists_cocontinuous_pushforward_fst hq f hX hY π hπl
  have := isLeftAdjoint_colourFunctor (isSymmetricMonoidalFunctor_pullback hq
    (pathReplacement.proj f)) adjp
  have := isLeftAdjoint_colourFunctor (isSymmetricMonoidalFunctor_pullback hq
    (fibreProduct.fst π f)) adjG'
  let adj := Adjunction.ofIsLeftAdjoint (colourPullback hq (pathReplacement.proj f))
  let adj' := Adjunction.ofIsLeftAdjoint (colourPullback hq (fibreProduct.fst π f))
  let R := (colourPullback hq (pathReplacement.proj f)).rightAdjoint
  let R' := (colourPullback hq (fibreProduct.fst π f)).rightAdjoint
  let _ : R'.CommShift ℤ := adj'.rightAdjointCommShift ℤ
  have := adj'.commShift_of_leftAdjoint ℤ
  have : R'.IsTriangulated := adj'.isTriangulated_rightAdjoint
  have : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) R' :=
    preservesCoproducts_colourRightAdjoint _ (hco P) adjG' hG' adj'
  obtain ⟨e, -⟩ := exists_exchangeIso hq f hX hY π hπl adj adj'
  -- dualisable sheaves
  obtain ⟨κ, n, hn, hndet⟩ := hX.exists_dualisable_detecting hq hsm hpres hst hmod hadj
  choose d hd using hn
  let S := colourPullback hq (fibreProduct.snd (𝟙 Y) f)
  let p' := colourPullback hq (fibreProduct.toPathReplacement π f)
  let q' := colourPullback hq (fibreProduct.fst π f)
  let j : S ⋙ p' ≅ colourPullback hq (fibreProduct.snd π f) :=
    colourMapComp _ _ (isSymmetricMonoidalFunctor_pullback hq _)
      ((pullback_comp _ _).symm.trans (congrArg Prestack.pullback
        (fibreProduct.toPathReplacement_snd π f)))
  let pair := fun a : κ => (letI := (hd a).some
    letI := Functor.Monoidal.mapExactPairing S (n a) (d a)
    Functor.Monoidal.mapExactPairing p' (S.obj (n a)) (S.obj (d a)))
  let LR := fun a : κ => q' ⋙ tensorRight (p'.obj (S.obj (n a)))
  let Q := fun a : κ => tensorRight (p'.obj (S.obj (d a))) ⋙ R'
  refine Functor.isRightAdjoint_of_forall_comp.{u} q' (L := LR) (R := Q)
    (fun a => adj'.comp (letI := pair a; tensorRightAdjunction _ _)) (fun W hW => ?_)
    fun a M => ?_
  · refine fibreProduct.isZero_of_exterior_products_leftFibration hq f hX hY π hπl
      (fun m => m) n (fun a => ⟨d a, hd a⟩)
      (fun V hV => (IsZero.iff_id_eq_zero V).2 ((hV V).elim _ _)) hndet W fun m a => ?_
    let _ := pair a
    let i : q'.obj m ⊗ p'.obj (S.obj (n a)) ≅
        q'.obj m ⊗ (colourPullback hq (fibreProduct.snd π f)).obj (n a) :=
      whiskerLeftIso _ (j.app (n a))
    exact (((i.homCongr (Iso.refl W)).symm.trans (tensorRightHomEquiv _ _ _ W)).trans
      (adj'.homEquiv _ _)).subsingleton_congr.2 ⟨fun g g' => (hW a).eq_of_tgt g g'⟩
  · -- pushforward along `f` of the sheaf on `X`
    obtain ⟨adjf⟩ := nonempty_adjunction_of_pathReplacement hq f adj
    obtain ⟨V, ⟨pV⟩⟩ := hf adjf _ _ (hd a)
    let _ : ExactPairing V (R.obj (S.obj (d a))) := pV
    let _ : ExactPairing ((colourPullback hq π).obj V)
        ((R ⋙ colourPullback hq π).obj (S.obj (d a))) :=
      Functor.Monoidal.mapExactPairing (colourPullback hq π) V (R.obj (S.obj (d a)))
    have := isRightAdjoint_comp_tensorRight_comp adj'
      (fun N => isIso_projectionMap_fst_of_leftFibration hq f hX hY π hπl adj' N
        (p'.obj (S.obj (d a))))
      ⟨(colourPullback hq π).obj V, ⟨exactPairingCongrRight (e.app (S.obj (d a)))⟩⟩
    exact Functor.leftAdjointObjIsDefined_of_adjunction (Adjunction.ofIsRightAdjoint _) M

include hX hY hf in
/-- **A map of perfect stacks along which pushforward carries sheaves with a dual to such sheaves is
universally left adjointable.** -/
theorem isUniversallyLeftAdjointable_of_dualisable : IsUniversallyLeftAdjointable f := by
  have : InnerFibration (moduleFamilyProj k) := hq.1.1
  have := quasicategory_moduleFamily k
  refine IsUniversallyLeftAdjointable.of_isRightAdjoint (isEquivalence_toAnimated k) fun A t => ?_
  have h₁ : (sheafPullback (fibreProduct.snd (𝟙 Y) t)).IsEquivalence :=
    isEquivalence_hoFunctor_map (pathReplacement.isEquivalence_underlyingPullback_snd t)
  have h₂ : (sheafPullback (fibreProduct.toFibreProductProj f t)).IsEquivalence :=
    isEquivalence_hoFunctor_map
      (fibreProduct.isEquivalence_underlyingPullback_toFibreProductProj f t)
  have h₃ := isRightAdjoint_colourPullback_fst hq f hX hY hf (pathReplacement.proj t)
    (pathReplacement.leftFibrations_dgPoints t)
  have h₄ := isRightAdjoint_sheafPullback (fibreProduct.fst (pathReplacement.proj t) f) h₃
  rw [← fibreProduct.toPathReplacement_snd, ← fibreProduct.toFibreProductProj_fst,
    sheafPullback_comp, sheafPullback_comp]
  infer_instance

end SatakeTheory.CoarseFunctor
