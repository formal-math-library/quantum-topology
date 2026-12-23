/-
The maps of four variables that belong to families of algebras.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ChainDiagrams
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Labelling.AlgHom

/-!
# The maps of four variables of families of algebras

Whether a map of four variables to a row belongs to a family of chains of maps between algebras is
decided at the vertices of the chains.

## Main results

* `Supplements.AlgFamilies.exists_algTotal_eq`: the same for maps of three variables.
* `Supplements.AlgFamilies.exists_algHom_eq`: a map of four variables over pointed finite sets is
  that of a family of algebras if it is so at every vertex of the chains.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat HigherCat HigherCat.Bridge ComparisonTheorems.TCPresentation

namespace Supplements.AlgFamilies

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
  {ι : Y ⟶ rowsAmbient 𝒱 n} {K : Fin (n + 1 + m) → SimplexCategory} {L : SSet.{u}}

/-- The vertices of a family of maps are determined by its restrictions to the vertices of the
first variable. -/
theorem uncurry_app_eq {O D V : SSet.{u}} {F F' : L ⟶ (ihom D).obj ((ihom O).obj V)} {j : D _⦋0⦌}
    (h : inclAt O j ▷ L ≫ totalMap F = inclAt O j ▷ L ≫ totalMap F') (x : L _⦋0⦌) :
    (MonoidalClosed.uncurry F).app (op ⦋0⦌) (j, x) =
      (MonoidalClosed.uncurry F').app (op ⦋0⦌) (j, x) := by
  have e (F : L ⟶ (ihom D).obj ((ihom O).obj V)) : inclAt O j ▷ L ≫ totalMap F =
      MonoidalClosed.uncurry (lift (SSet.const j) (𝟙 L) ≫ MonoidalClosed.uncurry F) := by
    rw [MonoidalClosed.uncurry_natural_left, totalMap, ← Category.assoc]
    exact congrArg (· ≫ _) (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  have hx : (lift (SSet.const j) (𝟙 L)).app _ x = (j, x) := Prod.ext (const_app_zero j x) rfl
  rw [e, e] at h
  rw [← hx]
  exact congrArg (fun φ => φ.app (op ⦋0⦌) x) (MonoidalClosed.uncurry_injective h)

variable (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l)) (hι : IsAlgRowsEmbedding π ι)

include hι in
/-- A map of three variables over pointed finite sets has its values in the power of the row if it
is that of a family of algebras at every vertex of the chains. -/
theorem range_le_levelPower
    {T : chainDomain n m K ⊗ L ⟶ rowBase 𝒱 n (1 : ℕ) ((dropFunctor (n + 1) m).obj K)}
    (hT : T ≫ fst _ _ ≫ (ihom _).map (π.app _) =
      T ≫ snd _ _ ≫ MonoidalClosed.curry (InfinityCat.gammaBase.{u} n (1 : ℕ)))
    (h : ∀ j, ∃ y : L ⟶ (Y.obj (1 : ℕ)).obj (op K),
      inclAt _ j ▷ L ≫ algTotal ι y = inclAt _ j ▷ L ≫ T) :
    Subcomplex.range T ≤ levelPower π n K := by
  have h₀ (z : (chainDomain n m K ⊗ L : SSet.{u}) _⦋0⦌) :
      T.app _ z ∈ (levelPower π n K).obj (op ⦋0⦌) := by
    obtain ⟨y, hy⟩ := h z.1.2
    obtain ⟨F, hF, -, -⟩ := exists_algTotal_eq_comp hι y
    have hz : (inclAt _ z.1.2 ▷ L).app _ (z.1.1, z.2) = z :=
      Prod.ext (Prod.ext rfl (const_app_zero z.1.2 z.1.1)) rfl
    have e := congrArg (fun φ => φ.app _ (z.1.1, z.2)) hy
    rw [hF] at e
    exact Set.mem_of_eq_of_mem ((congrArg (T.app _) hz).symm.trans e.symm)
      ((totalMap F).app _ ((inclAt _ z.1.2 ▷ L).app _ (z.1.1, z.2))).2
  refine le_inf (range_le_eqLocus_iff.2 hT) ?_
  rintro q _ ⟨z, rfl⟩ v
  have e := (h₀ ((chainDomain n m K ⊗ L).map v.op z)).2 (𝟙 _)
  rw [op_id, Functor.map_id_apply, NatTrans.naturality_apply] at e
  exact e

include hπ hι

/-- A map of three variables over the base is that of a family of algebras if it is so at every
vertex of the chains. -/
theorem exists_algTotal_eq
    {T : chainDomain n m K ⊗ L ⟶ rowBase 𝒱 n (1 : ℕ) ((dropFunctor (n + 1) m).obj K)}
    (hT : T ≫ fst _ _ ≫ (ihom _).map (π.app _) =
      T ≫ snd _ _ ≫ MonoidalClosed.curry (InfinityCat.gammaBase.{u} n (1 : ℕ)))
    (hb : T ≫ snd _ _ = fst _ _ ≫ fst _ _ ≫ NDelta.overProj.{u} _)
    (h : ∀ j, ∃ y : L ⟶ (Y.obj (1 : ℕ)).obj (op K),
      inclAt _ j ▷ L ≫ algTotal ι y = inclAt _ j ▷ L ≫ T) :
    ∃ G : L ⟶ (Y.obj (1 : ℕ)).obj (op K), algTotal ι G = T := by
  let O := NDelta.over.{u} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
  obtain ⟨F, hF⟩ := exists_totalMap_eq
    (Subcomplex.lift T (range_le_levelPower hι hT h))
  have hFT : totalMap F ≫ (levelPower π n K).ι = T := hF ▸ Subcomplex.lift_ι _ _
  have hFj (j) : ∃ (y : L ⟶ (Y.obj (1 : ℕ)).obj (op K)) (F' : L ⟶ levelChains π n K),
      algTotal ι y = totalMap F' ≫ (levelPower π n K).ι ∧
        (∀ j x, (MonoidalClosed.uncurry F').app (op ⦋0⦌) (j, x) ∈
          (rowAlg π n (1 : ℕ) _ _).obj (op ⦋0⦌)) ∧
        inclAt _ j ▷ L ≫ totalMap F = inclAt _ j ▷ L ≫ totalMap F' := by
    obtain ⟨y, hy⟩ := h j
    obtain ⟨F', hF', -, hFv⟩ := exists_algTotal_eq_comp hι y
    refine ⟨y, F', hF', hFv, (cancel_mono (levelPower π n K).ι).1 ?_⟩
    rw [Category.assoc, Category.assoc, hFT, ← hy]
    exact congrArg (_ ≫ ·) hF'
  obtain ⟨G, hG⟩ := exists_level_family hπ hι (F := F) (by
      rw [deltaPower.proj, reassoc_of% hFT, hb]) (fun j x => by
      obtain ⟨y, F', -, hF', e⟩ := hFj j
      exact Set.mem_of_eq_of_mem (uncurry_app_eq e x) (hF' j x)) fun x e => by
      obtain ⟨y, F', hy, -, h⟩ := hFj x.2
      have hx : (inclAt O x.2 ▷ L).app _ (O.σ 0 x.1, e) = ((chainDomain n m K).σ 0 x, e) :=
        Prod.ext (Prod.ext rfl (const_app_one x.2 (O.σ 0 x.1))) rfl
      have h' : levelValue (y ≫ (ι.app (1 : ℕ)).app (op K)) =
          totalMap F' ≫ powerEval _ n (1 : ℕ) :=
        (congrArg (· ≫ rowEval 𝒱 (1 : ℕ) _) hy).trans (Category.assoc _ _ _)
      refine isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) ?_
        (isEquivalenceEdge_levelValue hπ hι y x e)
      rw [h', ← hx]
      have h'' := congrArg (fun φ => (φ ≫ powerEval _ n (1 : ℕ)).app _ (O.σ 0 x.1, e)) h
      simp only [Category.assoc] at h''
      exact h''.symm
  exact ⟨G, (congrArg totalMap hG).trans ((totalMap_map F _).trans hFT)⟩

/-- A map of four variables over pointed finite sets is that of a family of algebras if it is so at
every vertex of the chains. -/
theorem exists_algHom_eq {H : levelDomain n m (1 : ℕ) K ⊗ L ⟶
      𝒱.obj (op ((dropFunctor (n + 1) m).obj K))}
    (hH : H ≫ π.app _ = fst _ _ ≫ algCells n m K)
    (h : ∀ j, ∃ y : L ⟶ (Y.obj (1 : ℕ)).obj (op K),
      inclAt _ j ▷ L ≫ algHom ι y = inclAt _ j ▷ L ≫ H) :
    ∃ G : L ⟶ (Y.obj (1 : ℕ)).obj (op K), algHom ι G = H := by
  let U := gammaUnder.{u}.obj (op ((1 : ℕ) : SegalGamma))
  let O := NDelta.over.{u} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
  let D := SSet.stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n))
  let β : U ⊗ ((O ⊗ D) ⊗ L) ⟶ ((U ⊗ O) ⊗ D) ⊗ L := (α_ U (O ⊗ D) L).inv ≫ (α_ U O D).inv ▷ L
  let b : (O ⊗ D) ⊗ L ⟶ NDelta.{u} n := fst _ _ ≫ fst _ _ ≫ NDelta.overProj.{u} _
  have hβ (G : L ⟶ (Y.obj (1 : ℕ)).obj (op K)) :
      algTotal ι G = lift (MonoidalClosed.curry (β ≫ algHom ι G)) b := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ((levelBase_eq hι G).trans (lift_snd _ _).symm)
    refine MonoidalClosed.uncurry_injective ?_
    rw [lift_fst, MonoidalClosed.uncurry_curry]
    exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
  obtain ⟨G, hG⟩ := exists_algTotal_eq hπ hι (T := lift (MonoidalClosed.curry (β ≫ H)) b) (by
      rw [lift_fst_assoc, lift_snd_assoc, ← MonoidalClosed.curry_natural_right, Category.assoc, hH]
      refine MonoidalClosed.uncurry_injective ?_
      rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry]
      exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl) (lift_snd _ _)
    fun j => by
      obtain ⟨y, hy⟩ := h j
      have e : U ◁ (inclAt O j ▷ L) ≫ β = (α_ U O L).inv ≫ inclAt (U ⊗ O) j ▷ L :=
        SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
      refine ⟨y, ?_⟩
      rw [hβ, comp_lift, comp_lift, ← MonoidalClosed.curry_natural_left,
        ← MonoidalClosed.curry_natural_left, reassoc_of% e, reassoc_of% e, hy]
  have e : β ≫ algHom ι G = β ≫ H := MonoidalClosed.curry_injective ((lift_fst _ b).symm.trans
    ((congrArg (· ≫ fst _ _) ((hβ G).symm.trans hG)).trans (lift_fst _ b)))
  exact ⟨G, (cancel_epi β).1 e⟩

end Supplements.AlgFamilies
