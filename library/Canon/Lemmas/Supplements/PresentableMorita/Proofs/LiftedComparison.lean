import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.Values
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.LastDirection
import Canon.Lemmas.FieldTheoryResults.DefectTriple.SectionPairs

/-!
# Algebras with points are lifted algebras

The composite algebras with points of a pair of Morita categories are the lifted algebras: the
algebras over composite algebras whose structure maps keep the points.

## Main definitions

* `Supplements.IsMonoidalFibration.liftedIncl`, `Supplements.IsMonoidalFibration.algebrasIncl`:
  lifted algebras and composite algebras as maps into the powers.

## Main results

* `Supplements.IsMonoidalFibration.isEmbedding_liftedIncl`
* `Supplements.PointedMorita.exists_iso_liftedAlgebras`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherCat.Bridge InfinityCat

noncomputable section

namespace Supplements

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} {n : ℕ}

/-- A symmetric monoidal infinity-category of points is a monoidal fibration. -/
theorem IsPointing.isMonoidalFibration (h : IsPointing q w) : IsMonoidalFibration q w :=
  ⟨h.isSymmetricMonoidal, h.hasGoodRelativeTensorProducts, h.isCoCartesianFibration,
    h.isSymmetricMonoidal_comp⟩

/-- The algebras with a property of a power as diagrams. -/
abbrev predDiagrams (q : V ⟶ NFin.{u}) (k : SegalGamma)
    (Q : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ (deltaPower q n k : SSet.{u})) → Prop)
    (I : Fin n → SimplexCategory) : (predAlg (deltaPower.proj q n k) Q I : SSet.{u}) ⟶
      (ihom (NDelta.over.{u} I)).obj ((ihom (gammaUnder.{u}.obj (op k))).obj V ⊗ NDelta.{u} n) :=
  (predAlg _ Q I).ι ≫ (ihom _).map (deltaPower q n k).ι

/-- The map of three variables of a family of algebras gives the values of its diagrams. -/
theorem algFamily_eq {k : SegalGamma} {I : Fin n → SimplexCategory} {L : SSet.{u}}
    {Q : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ (deltaPower q n k : SSet.{u})) → Prop}
    (φ : L ⟶ (predAlg (deltaPower.proj q n k) Q I : SSet.{u})) :
    algFamily φ = _ ◁ (φ ≫ predDiagrams q k Q I) ≫ diagramValue _ _ _ V := by
  rw [whiskerLeft_comp_diagramValue, ← Category.assoc φ, MonoidalClosed.uncurry_natural_right,
    Category.assoc]
  rfl

/-- A map whose composite factors through a simplicial subset lands over its image. -/
theorem range_le_preimage_image {P X Y Z : SSet.{u}} {A : Z.Subcomplex} {a : P ⟶ X} {γ : X ⟶ Y}
    {f : Z ⟶ Y} (c : P ⟶ (A : SSet.{u})) (e : c ≫ A.ι ≫ f = a ≫ γ) :
    SSet.Subcomplex.range a ≤ (A.image f).preimage γ := by
  rintro m _ ⟨x, rfl⟩
  exact ⟨_, (c.app m x).2, ConcreteCategory.congr_hom (NatTrans.congr_app e m) x⟩

/-- The map of uple spaces of algebras given by a map over the base, in larger simplicial sets. -/
theorem predUpleMap_comp_predUpleIncl_map {C C' D D' : SSet.{u}} {p : C ⟶ NDelta.{u} n}
    {p' : C' ⟶ NDelta.{u} n} {P : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ C) → Prop}
    {P' : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ C') → Prop} (φ : C' ⟶ C)
    (hP' : PredStable p' P') (hP : PredStable p P) (hφ : φ ≫ p = p')
    (hPP : ∀ I (M : NDelta.over.{u} I ⟶ C'), M ≫ p' = NDelta.overProj.{u} I → P' I M →
      P I (M ≫ φ)) {i : C ⟶ D} {i' : C' ⟶ D'} {ψ : D' ⟶ D} (hi : φ ≫ i = i' ≫ ψ) :
    predUpleMap φ hP' hP hφ hPP ≫ predUpleIncl hP ≫ (algAmbient n).map i =
      (predUpleIncl hP' ≫ (algAmbient n).map i') ≫ (algAmbient n).map ψ := by
  rw [← Category.assoc, predUpleMap_predUpleIncl, Category.assoc, ← Functor.map_comp, hi,
    Functor.map_comp, Category.assoc]

namespace IsMonoidalFibration

variable (h : IsMonoidalFibration q w) (k : SegalGamma) (I : Fin n → SimplexCategory)

/-- Forgetting points composes the diagrams with the fibration. -/
theorem forgetAlg_comp_predDiagrams : h.forgetAlg k I ≫ predDiagrams q k _ I =
    predDiagrams (w ≫ q) k _ I ≫ (ihom _).map ((ihom _).map w ▷ NDelta.{u} n) := by
  rw [forgetAlg, SSet.Subcomplex.lift_ι_assoc, Category.assoc, ← Functor.map_comp,
    deltaPowerPush_ι, Functor.map_comp, ← Category.assoc]

/-- Lifted algebras are algebras with points. -/
theorem range_predDiagrams_le :
    SSet.Subcomplex.range (predDiagrams (w ≫ q) k (h.IsLifted k) I) ≤ pointedAlgebras q w k I := by
  refine le_inf ?_ ?_
  · rw [← predAlg_isComposite]
    exact range_le_preimage_image _ (h.forgetAlg_comp_predDiagrams k I)
  · rintro m _ ⟨x, rfl⟩ v
    refine mem_coCartesianDiagrams _ fun φ o g => ?_
    have hx := h.isCoCartesianEdge_algFamily k I (𝟙 _) (g, o) ((h.lifted k I).map v.op x)
    rw [algFamily_eq, Category.id_comp] at hx
    obtain rfl : φ = (SimplexCategory.σ 0).op := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
    have e := NatTrans.naturality_apply (predDiagrams (w ≫ q) k (h.IsLifted k) I)
      (v.op ≫ (SimplexCategory.σ 0).op) x
    rw [Functor.map_comp_apply, Functor.map_comp_apply] at e
    exact (congrArg (fun t => IsCoCartesianEdge w ((diagramValue _ _ _ W).app (op ⦋1⦌)
      ((g, o), t))) e).mp hx

/-- Algebras with points are lifted algebras. -/
theorem le_range_predDiagrams :
    pointedAlgebras q w k I ≤ SSet.Subcomplex.range (predDiagrams (w ≫ q) k (h.IsLifted k) I) := by
  let S := pointedAlgebras q w k I
  obtain ⟨b, hb⟩ : ∃ b : (S : SSet.{u}) ⟶ composite q k I, b ≫ predDiagrams q k _ I =
      S.ι ≫ (ihom _).map ((ihom _).map w ▷ NDelta.{u} n) := by
    refine FieldTheoryResults.DefectTriple.exists_fac_mono _ _ ?_
    rintro m _ ⟨x, rfl⟩
    obtain ⟨y, hy, hyx⟩ := x.2.1
    rw [← predAlg_isComposite] at hy
    exact ⟨⟨y, hy⟩, hyx⟩
  let F := _ ◁ S.ι ≫ diagramValue (gammaUnder.{u}.obj (op k)) (NDelta.over.{u} I) (NDelta.{u} n) W
  have hF : F ≫ w = algFamily b := by
    rw [algFamily_eq, hb, MonoidalCategory.whiskerLeft_comp_assoc, ← diagramValue_comp,
      Category.assoc]
  obtain ⟨l, hlF, hlb⟩ := h.exists_hom_lifted k I b F hF fun e x => by
    have hx := x.2.2 (𝟙 _)
    rw [op_id, Functor.map_id_apply] at hx
    exact isCoCartesianEdge_diagramValue ((coCartesianDiagrams _ _ _ w).map _ hx) e
  have hl : l ≫ predDiagrams (w ≫ q) k _ I = S.ι := by
    refine diagrams_ext (by rw [← algFamily_eq, hlF]) ?_
    rw [← uncurry_comp_map_snd w, Category.assoc, ← forgetAlg_comp_predDiagrams,
      reassoc_of% hlb, hb, uncurry_comp_map_snd]
  exact fun m x hx => ⟨l.app m ⟨x, hx⟩, ConcreteCategory.congr_hom (NatTrans.congr_app hl m) _⟩

/-- **Chains of lifted algebras are chains of algebras with points.** -/
theorem range_chains (D : SSet.{u}) :
    SSet.Subcomplex.range (((core ((ihom D).obj (h.lifted k I))).ι ≫ (ihom D).map
      (predAlg _ _ I).ι) ≫ (ihom D).map ((ihom _).map (deltaPower (w ≫ q) n k).ι)) =
        chainsIn D (pointedAlgebras q w k I) := by
  have e := le_antisymm (h.range_predDiagrams_le k I) (h.le_range_predDiagrams k I)
  rw [SSet.Subcomplex.range_comp, range_core_image, SSet.Subcomplex.image_eq_range, e]

variable (hn : 1 ≤ n)

/-- Lifted algebras are maps into the powers of `W`. -/
def liftedIncl : h.liftedAlgebras hn ⟶ gammaAmbient W n :=
  predFamilyIncl (fun f => deltaPowerMap_proj (w ≫ q) n f) (h.predStable_isLifted hn)
    (h.isLifted_comp_deltaPowerMap hn) ≫
      imageTrans (F₂ := MonoidalClosed.internalHom.flip.obj W) (algAmbient n)
        (fun k => (deltaPower (w ≫ q) n k).ι) fun f => deltaPowerMap_ι (w ≫ q) n f

/-- Composite algebras are maps into the powers of `V`. -/
def algebrasIncl : h.algebras hn ⟶ gammaAmbient V n :=
  predFamilyIncl (fun f => deltaPowerMap_proj q n f)
    (exists_predStable_deltaPower h.base hn h.good).1
    (exists_predStable_deltaPower h.base hn h.good).2 ≫
      imageTrans (F₂ := MonoidalClosed.internalHom.flip.obj V) (algAmbient n)
        (fun k => (deltaPower q n k).ι) fun f => deltaPowerMap_ι q n f

/-- The composite algebras are embedded. -/
theorem isAlgGammaEmbedding_algebrasIncl : IsAlgGammaEmbedding q (h.algebrasIncl hn) :=
  fun k K => mono_and_range_predUpleIncl_comp (deltaPower q n k).ι
    ((exists_predStable_deltaPower h.base hn h.good).1 k) K

/-- The chains of lifted algebras are those of algebras with points. -/
theorem mono_and_range_liftedIncl (K : Fin (n + 1) → SimplexCategory) :
    Mono (((h.liftedIncl hn).app k).app (op K)) ∧
      SSet.Subcomplex.range (((h.liftedIncl hn).app k).app (op K)) =
        chainsIn (SSet.stdSimplex.obj (K (Fin.last n)))
          (pointedAlgebras q w k ((initFunctor n).obj K)) := by
  have := mono_algAmbient_map_app (n := n) (deltaPower (w ≫ q) n k).ι (op K)
  exact ⟨@mono_comp _ _ _ _ _ _ (mono_predIncl (deltaPower.proj (w ≫ q) n k) (h.IsLifted k) K) _
    this, h.range_chains k _ _⟩

/-- Forgetting points composes with the fibration. -/
theorem forget_comp_algebrasIncl :
    h.forget hn ≫ h.algebrasIncl hn = h.liftedIncl hn ≫ gammaAmbientMap w n := by
  refine NatTrans.ext (funext fun k => ?_)
  exact predUpleMap_comp_predUpleIncl_map (h.push n k) (h.predStable_isLifted hn k)
    ((exists_predStable_deltaPower h.base hn h.good).1 k)
    (deltaPowerPush_proj rfl h.isCoCartesianEdge_app n k) (fun _ _ _ hP => hP.1)
    (deltaPowerPush_ι rfl h.isCoCartesianEdge_app n k)

/-- Lifted algebras are the maps into the powers of `W` that are composite algebras without their
points and whose members have points. -/
theorem isEmbedding_liftedIncl (h' : IsPointing q w) (K : Fin (n + 1) → SimplexCategory) :
    Mono (((h.liftedIncl hn).app k).app (op K)) ∧
      SSet.Subcomplex.range (((h.liftedIncl hn).app k).app (op K)) =
        (SSet.Subcomplex.range (((h.algebrasIncl hn).app k).app (op K))).preimage
          (((gammaAmbientMap w n).app k).app (op K)) ⊓ coCartesianMembers w n k K :=
  ⟨(h.mono_and_range_liftedIncl k hn K).1, (h.mono_and_range_liftedIncl k hn K).2.trans
    ((chainsIn_pointedAlgebras h' k K).trans (congrArg (fun a => SSet.Subcomplex.preimage a _ ⊓ _)
      (h.isAlgGammaEmbedding_algebrasIncl hn k K).2.symm))⟩

end IsMonoidalFibration

/-- **Algebras with points are lifted algebras**, compatibly with the maps that forget the
points. -/
theorem PointedMorita.exists_iso_liftedAlgebras (P : PointedMorita q w n) (h : IsPointing q w)
    (hn : 1 ≤ n) :
    ∃ (a : P.pointed ≅ h.isMonoidalFibration.liftedAlgebras hn)
      (b : P.plain ≅ h.isMonoidalFibration.algebras hn),
      a.hom ≫ h.isMonoidalFibration.forget hn = P.forget ≫ b.hom := by
  let h' := h.isMonoidalFibration
  have hV := h'.isAlgGammaEmbedding_algebrasIncl hn
  obtain ⟨a, ha⟩ := exists_natIso_of_range_eq P.pointedι (h'.liftedIncl hn)
    (fun k K => (P.isEmbedding_pointedι k K.unop).1)
    (fun k K => (h'.mono_and_range_liftedIncl k hn K.unop).1) fun k K =>
      (P.range_pointedι h k K.unop).trans (h'.mono_and_range_liftedIncl k hn K.unop).2.symm
  obtain ⟨b, hb⟩ := exists_natIso_of_range_eq P.plainι (h'.algebrasIncl hn)
    (fun k K => (P.isEmbedding_plainι k K.unop).1) (fun k K => (hV k K.unop).1) fun k K =>
      (P.isEmbedding_plainι k K.unop).2.trans (hV k K.unop).2.symm
  have : ∀ k, Mono ((h'.algebrasIncl hn).app k) := fun k =>
    @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun K => (hV k K.unop).1
  have := NatTrans.mono_of_mono_app (h'.algebrasIncl hn)
  refine ⟨a, b, (cancel_mono (h'.algebrasIncl hn)).1 ?_⟩
  rw [Category.assoc, h'.forget_comp_algebrasIncl hn, reassoc_of% ha, Category.assoc, hb,
    P.forget_ι]

end Supplements

end
