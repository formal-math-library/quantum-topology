/-
Fibrewise complete Segal spaces of coCartesian fibrations.
-/
import Canon.Lemmas.LanglandsTheory.Tori.FamilyTransform.PointwiseTensor.Pairs
import Canon.Lemmas.PointedMorita.Proofs.FibrewiseComplete

/-!
# Fibrewise complete Segal spaces

Let `V` be a simplicial diagram of coCartesian fibrations over the nerve of a category, with maps
that keep coCartesian edges.  If the cores of the maps out of every simplex into the fibres of `V`
form complete Segal spaces, so do the cores of the maps into `V` over any given map to the base.

## Main definitions and results

* `SSet.ihomProj`: the maps out of a simplicial set into a diagram over a base.
* `HigherCat.isCompleteSegalSpace_fibreDiagram_iff`: completeness of the fibres as a square.
* `HigherCat.isCompleteSegalSpace_fibreDiagram_ihom`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory Limits InfinityCat
open CartesianMonoidalCategory (fst snd lift comp_lift lift_map)
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open HigherCat.Bridge (coreMaps)

namespace SSet

/-- The maps out of a simplicial set into a diagram over a base lie over the maps into the base. -/
noncomputable def ihomProj {C : Type*} [Category* C] {V : C ⥤ SSet.{u}} {N : SSet.{u}}
    (O : SSet.{u}) (p : V ⟶ (Functor.const C).obj N) :
    V ⋙ ihom O ⟶ (Functor.const C).obj ((ihom O).obj N) where
  app c := (ihom O).map (p.app c)
  naturality _ _ f := (ihom_map_comp_eq O (V.map f)
    ((p.naturality f).trans (Category.comp_id _))).trans (Category.comp_id _).symm

/-- A map to a fibre product keeps coCartesian edges if its members do. -/
theorem isCoCartesianEdge_lift {W A B P N : SSet.{u}} {a : P ⟶ A} {b : P ⟶ B} {p : A ⟶ N}
    {q : B ⟶ N} (sq : IsPullback a b p q) {x : W ⟶ A} {y : W ⟶ B} (w : x ≫ p = y ≫ q)
    {e : W _⦋1⦌} (hx : IsCoCartesianEdge p (x.app _ e)) (hy : IsCoCartesianEdge q (y.app _ e)) :
    IsCoCartesianEdge (a ≫ p) ((sq.lift x y w).app _ e) := by
  refine isCoCartesianEdge_comp_of_isPullback sq ?_ ?_
  · rwa [← NatTrans.comp_app_apply, sq.lift_fst]
  · rwa [← NatTrans.comp_app_apply, sq.lift_snd]

end SSet

namespace HigherCat

section Pairs

variable {V : SimplicialObject SSet.{u}} {N : SSet.{u}} {p : V ⟶ (Functor.const _).obj N}
  {s : N _⦋0⦌} {K P₀ P₁ : SSet.{u}} {r₀ : P₀ ⟶ N} {r₁ : P₁ ⟶ N} {a₀ b₀ : P₀ ⟶ V _⦋0⦌}
  {a₁ b₁ : P₁ ⟶ V _⦋1⦌} {d : V _⦋0⦌ ⟶ P₀} {f : V _⦋3⦌ ⟶ P₁} {g : P₀ ⟶ P₁}
  (sq₀ : IsPullback a₀ b₀ (p.app (op ⦋0⦌)) (p.app (op ⦋0⦌)))
  (sq₁ : IsPullback a₁ b₁ (p.app (op ⦋1⦌)) (p.app (op ⦋1⦌)))
  (hda : d ≫ a₀ = 𝟙 _) (hdb : d ≫ b₀ = 𝟙 _)
  (hfa : f ≫ a₁ = V.map (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)).op)
  (hfb : f ≫ b₁ = V.map (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).op)
  (hga : g ≫ a₁ = a₀ ≫ V.σ 0) (hgb : g ≫ b₁ = b₀ ≫ V.σ 0)

include sq₁ hda hdb hfa hfb hga hgb

/-- Opposite edges of totally degenerate tetrahedra are pairs of degenerate edges. -/
theorem map_const_comp_eq : V.map (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0).op ≫ f = d ≫ g :=
  sq₁.hom_ext
    (by rw [Category.assoc, hfa, map_const_comp_map, Category.assoc, hga, reassoc_of% hda])
    (by rw [Category.assoc, hfb, map_const_comp_map, Category.assoc, hgb, reassoc_of% hdb])

include sq₀ in
/-- Completeness of the maps into the fibres, as a square with fibre products over the base. -/
theorem isCompleteSegalSpace_fibreDiagram_iff [∀ a, Quasicategory ((fibreDiagram p s).obj a)]
    (hV : IsSegalSpace (fibreDiagram p s ⋙ coreMaps K))
    (ha₀ : a₀ ≫ p.app (op ⦋0⦌) = r₀) (ha₁ : a₁ ≫ p.app (op ⦋1⦌) = r₁)
    (hc : V.map (SimplexCategory.const ⦋3⦌ ⦋0⦌ 0).op ≫ p.app (op ⦋3⦌) = p.app (op ⦋0⦌))
    (hd : d ≫ r₀ = p.app (op ⦋0⦌)) (hf : f ≫ r₁ = p.app (op ⦋3⦌)) (hg : g ≫ r₁ = r₀) :
    IsCompleteSegalSpace (fibreDiagram p s ⋙ coreMaps K) ↔ IsHomotopyPullback
      (InfinityCat.coreMap ((ihom K).map (fibreOverMap _ hc s)))
      (InfinityCat.coreMap ((ihom K).map (fibreOverMap d hd s)))
      (InfinityCat.coreMap ((ihom K).map (fibreOverMap f hf s)))
      (InfinityCat.coreMap ((ihom K).map (fibreOverMap g hg s))) := by
  have hb₀ : b₀ ≫ p.app (op ⦋0⦌) = r₀ := sq₀.w.symm.trans ha₀
  have hb₁ : b₁ ≫ p.app (op ⦋1⦌) = r₁ := sq₁.w.symm.trans ha₁
  have := isIso_lift_fibreOverMap sq₀ ha₀ hb₀ s
  have := isIso_lift_fibreOverMap sq₁ ha₁ hb₁ s
  rw [isCompleteSegalSpace_comp_coreMaps_iff hV]
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _)
    (isWeakEquivalence_id _)
    (isWeakEquivalence_of_isIso ((coreMaps K).map (lift (fibreOverMap a₀ ha₀ s)
      (fibreOverMap b₀ hb₀ s))))
    (isWeakEquivalence_of_isIso ((coreMaps K).map (lift (fibreOverMap a₁ ha₁ s)
      (fibreOverMap b₁ hb₁ s)))) ?_ ?_ ?_ ?_ ?_ ?_).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · refine ((coreMaps K).map_comp _ _).symm.trans (.trans ?_ (Category.id_comp _).symm)
    exact congrArg (coreMaps K).map ((comp_lift _ _ _).trans (congrArg₂ lift
      ((cancel_mono (fibre _ s).ι).1 (.trans (by simp [hda]) (Category.id_comp _).symm))
      ((cancel_mono (fibre _ s).ι).1 (.trans (by simp [hdb]) (Category.id_comp _).symm))))
  · refine ((coreMaps K).map_comp _ _).symm.trans (.trans ?_ (Category.id_comp _).symm)
    exact congrArg (coreMaps K).map ((comp_lift _ _ _).trans (congrArg₂ lift
      ((cancel_mono (fibre _ s).ι).1 (by simp [fibreDiagram, hfa]))
      ((cancel_mono (fibre _ s).ι).1 (by simp [fibreDiagram, hfb]))))
  · refine ((coreMaps K).map_comp _ _).symm.trans (.trans ?_ ((coreMaps K).map_comp _ _))
    refine congrArg (coreMaps K).map ((comp_lift _ _ _).trans (.trans (congrArg₂ lift
      ((cancel_mono (fibre _ s).ι).1 ?_) ((cancel_mono (fibre _ s).ι).1 ?_))
      (lift_map _ _ _ _).symm))
    · simp [fibreDiagram, hga, SimplicialObject.σ]
    · simp [fibreDiagram, hgb, SimplicialObject.σ]
  · refine ((coreMaps K).map_comp _ _).symm.trans (.trans ?_ ((coreMaps K).map_comp _ _))
    exact congrArg (coreMaps K).map ((cancel_mono (fibre _ s).ι).1
      (by simp [map_const_comp_eq sq₁ hda hdb hfa hfb hga hgb]))
  · refine ((coreMaps K).map_comp _ _).symm.trans (.trans ?_ ((coreMaps K).map_comp _ _))
    exact congrArg (coreMaps K).map (map_const_comp_lift _)

end Pairs

variable {D : Type u} [Category.{0} D] {I : Type} [SmallCategory I] (G : I ⥤ D) (G' : D ⥤ I)
  (h₁ : G ⋙ G' = 𝟭 I) (h₂ : G' ⋙ G = 𝟭 D) {V : SimplicialObject SSet.{u}}
  {p : V ⟶ (Functor.const _).obj (nerve D)} (hp : ∀ a, IsCoCartesianFibration (p.app a))
  (he : ∀ {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) (e : (V.obj a) _⦋1⦌),
    IsCoCartesianEdge (p.app a) e → IsCoCartesianEdge (p.app b) ((V.map f).app _ e))
  (h : ∀ (c : (nerve D) _⦋0⦌) (j : ℕ),
    IsCompleteSegalSpace (fibreDiagram p c ⋙ coreMaps Δ[j]))

include h₁ h₂ hp he h in
/-- A simplicial diagram of coCartesian fibrations which is fibrewise a complete Segal space is one
over every map to the base. -/
theorem isCompleteSegalSpace_fibreDiagram_ihom (O J : SSet.{u}) (t : O ⟶ nerve D) :
    IsCompleteSegalSpace (fibreDiagram (ihomProj O p) (homVertexEquiv O _ t) ⋙ coreMaps J) := by
  have hn {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b) : V.map f ≫ p.app b = p.app a :=
    (p.naturality f).trans (Category.comp_id _)
  have hi (a) := (hp a).1
  have q (c a) : Quasicategory ((fibreDiagram p c).obj a) := quasicategory_fibre (p.app a) c
  have q' (a) :
      Quasicategory ((fibreDiagram (ihomProj O p) (homVertexEquiv O _ t)).obj a) :=
    quasicategory_fibre ((ihom O).map (p.app a)) _
  have hS : IsSegalSpace (fibreDiagram (ihomProj O p) (homVertexEquiv O _ t) ⋙ coreMaps J) := by
    refine ⟨fun n => InfinityCat.kanComplex_core _, fun m n => ?_⟩
    refine isHomotopyPullback_coreMap_ihom_fibreOverMap (hp _) (hp _) (hp _) (hp _) (hn _) (hn _)
      (hn _) (hn _) (isHomotopyPullback_coreMap_ihom G G' h₁ h₂ (hp _) (hp _) (hp _) (hp _)
        (hn _) (hn _) (hn _) (hn _) ((V.map_comp _ _).symm.trans (.trans (congrArg V.map
          (Quiver.Hom.unop_inj ?_)) (V.map_comp _ _)))
        (he _) (he _) (he _) (he _) (fun c j => (h c j).1.2 m n) _) t
    ext i
    simp [SimplexCategory.subinterval, SimplexCategory.const, SimplexCategory.comp_toOrderHom]
    exact (Nat.zero_add m).symm
  have hx (a) : ∃ (P : SSet.{u}) (x y : P ⟶ V.obj a), IsPullback x y (p.app a) (p.app a) :=
    ⟨_, _, _, .of_hasPullback _ _⟩
  choose P x y sq using hx
  have hP (a) := (hp a).comp_of_isPullback (hp a) (sq a)
  have wf : V.map (SimplexCategory.mkOfLe (n := 3) 0 2 (by decide)).op ≫ p.app _ =
    V.map (SimplexCategory.mkOfLe (n := 3) 1 3 (by decide)).op ≫ p.app _ := by rw [hn, hn]
  have wg : (x _ ≫ V.σ 0) ≫ p.app (op ⦋1⦌) = (y _ ≫ V.σ 0) ≫ p.app (op ⦋1⦌) := by
    rw [Category.assoc, Category.assoc, SimplicialObject.σ, hn, (sq _).w]
  let d := (sq (op ⦋0⦌)).lift (𝟙 _) (𝟙 _) rfl
  let f := (sq (op ⦋1⦌)).lift _ _ wf
  let g := (sq (op ⦋1⦌)).lift _ _ wg
  have hda : d ≫ x _ = 𝟙 _ := (sq _).lift_fst _ _ _
  have hdb : d ≫ y _ = 𝟙 _ := (sq _).lift_snd _ _ _
  have hfa : f ≫ x _ = V.map _ := (sq _).lift_fst _ _ _
  have hfb : f ≫ y _ = V.map _ := (sq _).lift_snd _ _ _
  have hga : g ≫ x _ = x _ ≫ V.σ 0 := (sq _).lift_fst _ _ _
  have hgb : g ≫ y _ = y _ ≫ V.σ 0 := (sq _).lift_snd _ _ _
  have hd : d ≫ x _ ≫ p.app _ = p.app _ := by rw [reassoc_of% hda]
  have hf : f ≫ x _ ≫ p.app _ = p.app _ := by rw [reassoc_of% hfa, hn]
  have hg : g ≫ x _ ≫ p.app _ = x _ ≫ p.app _ := by
    rw [reassoc_of% hga, SimplicialObject.σ, hn]
  refine (isCompleteSegalSpace_fibreDiagram_iff (p := ihomProj O p) ((sq _).map (ihom O))
    ((sq _).map (ihom O)) ((ihom_map_comp_eq O _ hda).trans ((ihom O).map_id _))
    ((ihom_map_comp_eq O _ hdb).trans ((ihom O).map_id _)) (ihom_map_comp_eq O _ hfa)
    (ihom_map_comp_eq O _ hfb) ((ihom_map_comp_eq O _ hga).trans ((ihom O).map_comp _ _))
    ((ihom_map_comp_eq O _ hgb).trans ((ihom O).map_comp _ _)) hS
    (ihom_map_comp_eq O _ rfl) (ihom_map_comp_eq O _ rfl) (ihom_map_comp_eq O _ (hn _))
    (ihom_map_comp_eq O _ hd) (ihom_map_comp_eq O _ hf) (ihom_map_comp_eq O _ hg)).2
    (isHomotopyPullback_coreMap_ihom_fibreOverMap (hp _) (hp _) (hP _) (hP _) (hn _) hd hf hg
      (isHomotopyPullback_coreMap_ihom G G' h₁ h₂ (hp _) (hp _) (hP _) (hP _) (hn _) hd hf hg
        (map_const_comp_eq (sq _) hda hdb hfa hfb hga hgb) (he _)
        (fun e k => isCoCartesianEdge_lift (sq _) _ k k)
        (fun e k => isCoCartesianEdge_lift (sq _) _ (he _ _ k) (he _ _ k)) (fun e k => ?_)
        (fun c j => (isCompleteSegalSpace_fibreDiagram_iff (sq _) (sq _) hda hdb hfa hfb hga hgb
          (h c j).1 rfl rfl (hn _) hd hf hg).1 (h c j)) _) t)
  have k' := IsCoCartesianEdge.members_of_isPullback (B := nerve D) (hp _) (hp _) (sq _) k
  exact isCoCartesianEdge_lift (sq _) _ (he _ _ k'.1) (he _ _ k'.2)

end HigherCat
