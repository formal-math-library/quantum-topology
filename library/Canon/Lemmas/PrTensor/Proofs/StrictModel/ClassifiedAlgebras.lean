import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Complete
import Canon.Lemmas.ComparisonTheorems.TCPresentation.StrongArrows.AmbientPoints
import Canon.Lemmas.Links3.Proofs.InfinityCat.Quasicategory
import Canon.Lemmas.PrTensor.Proofs.Labelling.PointFamilies
import Canon.Lemmas.PrTensor.Proofs.StrictModel.ChainFamilies
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Points

/-!
# The completion of a diagram of algebras

A natural family of functions from the points of a `Γ`-object `P` to composite algebras in rows
extends to the completion of `P` in the direction of the chains of maps.  For the chains of maps
between composite algebras of a shape are the simplices of the simplicial set of these algebras,
and the simplices in the direction of the chains of `P` are carried to them.

## Main results

* `PrTensor.chainFamily_mem`: the simplices are carried to maps of algebras.
* `PrTensor.exists_classified_trans`: the extension to the completion.
-/

universe u a

noncomputable section

open CategoryTheory MonoidalCategory Opposite Simplicial InfinityCat HigherCat HigherCat.Bridge
open Canon.MultiSimplicialSpace (directionFunctor directionVertices directionFunctor_obj_self
  directionObjects selfSimplex)
open BraidedDualizability.BrTensModel (vertexDiagram)
open BraidedDualizability.BrTensModel.Small (UHom UTrans)
open ComparisonTheorems.TCPresentation (IsAlgRowsEmbedding)
open ComparisonTheorems.TCPresentation.StrongArrows (rowMaps exists_cell_iff)

namespace PrTensor

/-- The edges of the objects in a direction are equivalences. -/
theorem isEquivalenceEdge_of_mem_directionObjects {N : ℕ} {i : Fin N}
    {X : Canon.MultiSimplicialSpace.{a} N} {K : (Canon.MultiSimplex N)ᵒᵖ}
    {e : ((directionVertices i X).obj K) _⦋1⦌} (he : e ∈ (directionObjects i X K).obj (op ⦋1⦌)) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk' e) := by
  obtain ⟨x, hx, rfl⟩ := he
  have h := hx (𝟙 _)
  rw [op_id, Functor.map_id_apply] at h
  exact SSet.isEquivalenceEdge_mk'_app h _

/-- A family of maps whose vertices stay in a subcomplex of equivalences moves vertices along
equivalences. -/
theorem isEquivalenceEdge_of_mem_pinnedMaps {S : SSet.{a}} {T : S.Subcomplex}
    (hT : ∀ e ∈ T.obj (op ⦋1⦌), SSet.IsEquivalenceEdge_o (SSet.Edge.mk' e)) {P : SSet.{a}}
    {r : SimplexCategory} {s : ((ihom P).obj S).obj (op r)}
    (hs : s ∈ (Canon.pinnedMaps T P).obj (op r)) (k : P _⦋0⦌)
    (c : (SSet.stdSimplex.{a}.obj r) _⦋1⦌) :
    SSet.IsEquivalenceEdge_o (SSet.Edge.mk'
      ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm s)).app _ (P.σ 0 k, c))) := by
  have h := (Canon.range_le_pinnedMaps_iff T (SSet.yonedaEquiv.symm s)).1 (by
    rintro m _ ⟨x, rfl⟩
    exact (Canon.pinnedMaps T P).map _ hs) k
  refine SSet.isEquivalenceEdge_of_edge_eq (e := SSet.Edge.mk' _) ?_ (hT _ (h _ ⟨c, rfl⟩))
  exact congrArg ((MonoidalClosed.uncurry (SSet.yonedaEquiv.symm s)).app (op ⦋1⦌))
    (Prod.ext (InfinityCat.const_app_one k c) rfl)

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}

/-- Restriction along an equality of shapes and of rows keeps the composite algebras. -/
theorem exists_rowMaps_eq {k : SegalGamma} {g : k ⟶ k} (hg : g = 𝟙 k)
    {I I' : Fin n → SimplexCategory} {l l' : Fin m → SimplexCategory} (hI : I = I') (hl : l = l')
    {v : I ⟶ I'} (hv : v = eqToHom hI) {w : l ⟶ l'} (hw : w = eqToHom hl) :
    ∃ e : (rowAlg π n k I' l' : SSet.{u}) ⟶ rowAlg π n k I l,
      rowMaps π n k I' l' ≫
        (ihom _).map (((MonoidalClosed.pre (gammaUnder.{u}.map g.op)).app _ ≫
          (ihom _).map (𝒱.map w.op)) ▷ NDelta.{u} n) ≫
        (MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map v)).app _ = e ≫ rowMaps π n k I l := by
  subst hI hl hv hw hg
  refine ⟨𝟙 _, ?_⟩
  simp only [eqToHom_refl, op_id, CategoryTheory.Functor.map_id, MonoidalClosed.pre_id,
    id_whiskerRight, Category.id_comp, NatTrans.id_app]
  exact Category.comp_id _

variable (π) in
/-- The composite algebras of the shape and the row of a multi-index, as maps. -/
abbrev indexMaps (γ : Canon.SegalGamma) (K : Canon.MultiSimplex (n + 1 + m)) :
    (rowAlg π n (fromCanonGamma.obj γ) ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
      ((dropFunctor (n + 1) m).obj K) : SSet.{u}) ⟶ (shapeMaps 𝒱 n).obj (γ, op K) :=
  rowMaps π n (fromCanonGamma.obj γ) _ _

/-- The composite algebras do not depend on the length of the chains. -/
theorem exists_indexMaps_eq (γ : Canon.SegalGamma) {K K' : Canon.MultiSimplex (n + 1 + m)}
    (w : K ⟶ K') (hw : ∀ l, l ≠ chainIndex n m → ∃ h : K l = K' l, w l = eqToHom h) :
    ∃ e, indexMaps π γ K' ≫ (shapeMaps 𝒱 n).map (X := (γ, op K')) (Y := (γ, op K)) (𝟙 γ, w.op) =
      e ≫ indexMaps π γ K := by
  have h₁ (l : Fin n) : Fin.castAdd m l.castSucc ≠ chainIndex n m :=
    fun e => (Fin.castSucc_lt_last l).ne (Fin.castAdd_injective _ _ e)
  have h₂ (l : Fin m) : Fin.natAdd (n + 1) l ≠ chainIndex n m :=
    fun e => absurd (congrArg Fin.val e) (by simp; omega)
  exact exists_rowMaps_eq (π := π) (fromCanonGamma.map_id γ)
    (I := (initFunctor n).obj ((takeFunctor (n + 1) m).obj K))
    (I' := (initFunctor n).obj ((takeFunctor (n + 1) m).obj K'))
    (l := (dropFunctor (n + 1) m).obj K) (l' := (dropFunctor (n + 1) m).obj K')
    (funext fun l => (hw _ (h₁ l)).1) (funext fun l => (hw _ (h₂ l)).1)
    (v := (initFunctor n).map ((takeFunctor (n + 1) m).map w)) (funext fun l => by
      rw [Functor.eqToHom_proj]
      exact (hw _ (h₁ l)).2)
    (w := (dropFunctor (n + 1) m).map w) (funext fun l => by
      rw [Functor.eqToHom_proj]
      exact (hw _ (h₂ l)).2)

variable {P : Canon.GammaSpace.{a} (n + 1 + m)}
  {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} {ι : Y ⟶ rowsAmbient 𝒱 n}
  (f : ∀ p, (P.obj p) _⦋0⦌ → ((toGammaSpace (rowsAmbient 𝒱 n)).obj p) _⦋0⦌)
  (hf : ∀ ⦃p q : Canon.SegalGamma × (Canon.MultiSimplex (n + 1 + m))ᵒᵖ⦄ (φ : p ⟶ q)
    (x : (P.obj p) _⦋0⦌), f q ((P.map φ).app _ x) =
      ((toGammaSpace (rowsAmbient 𝒱 n)).map φ).app _ (f p x))
  (hι : IsAlgRowsEmbedding π ι)
  (h : ∀ p x, f p x ∈ Set.range (((toGammaSpaceMap ι).app p).app (op ⦋0⦌)))

include hι h in
/-- The simplices in the direction of the chains are carried to maps of algebras. -/
theorem chainFamily_mem (γ : Canon.SegalGamma) (K : Canon.MultiSimplex (n + 1 + m))
    (j : SimplexCategoryᵒᵖ)
    (x : ((directionVertices (chainIndex n m) (P.levels.obj γ)).obj (op K)).obj j) :
    (chainFamily f hf γ K).app j x ∈ (SSet.Subcomplex.range (indexMaps π γ K)).obj j := by
  obtain ⟨y, hy⟩ := h (γ, op ((directionFunctor (chainIndex n m) K).obj j.unop)) x
  obtain ⟨G, hG⟩ := (exists_cell_iff hι _).1 ⟨y, hy⟩
  obtain ⟨e, he⟩ := exists_indexMaps_eq (π := π) γ (intoDirection (chainIndex n m) K j.unop)
    fun l hl => ⟨_, intoDirection_of_ne hl⟩
  have e' : G ≫ e ≫ indexMaps π γ K =
      pointChain (f _ x) ≫ (shapeMaps 𝒱 n).map (X := (γ, op _)) (Y := (γ, op K))
        (𝟙 γ, (intoDirection (chainIndex n m) K j.unop).op) := by
    rw [← he, ← Category.assoc]
    exact congrArg (· ≫ _) hG
  exact ⟨e.app _ (G.app _ (SSet.stdSimplex.objEquiv.symm
    (eqToHom (directionFunctor_obj_self j.unop).symm))),
    congrArg (fun φ => φ.app j (SSet.stdSimplex.objEquiv.symm
      (eqToHom (directionFunctor_obj_self j.unop).symm))) e'⟩

include hι h in
/-- The family on the completion has values in the chains of maps of algebras. -/
theorem ambientTrans_mem (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    (p : Canon.SegalGamma × (Canon.MultiSimplex (n + 1 + m))ᵒᵖ) (r : SimplexCategoryᵒᵖ)
    (s : ((Canon.GammaSpace.classify (chainIndex n m) P).obj p).obj r) :
    ((ambientTrans f hf).app p).app r s ∈
      (SSet.Subcomplex.range ((toGammaSpaceMap ι).app p)).obj r := by
  obtain ⟨γ, ⟨K⟩⟩ := p
  obtain ⟨r⟩ := r
  have : Mono (indexMaps π γ K) := inferInstanceAs (Mono (rowMaps π n (fromCanonGamma.obj γ)
    ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K)) ((dropFunctor (n + 1) m).obj K)))
  obtain ⟨T, hT⟩ := (chainFamily f hf γ K).exists_lift (indexMaps π γ K)
    (chainFamily_mem f hf hι h γ K)
  let b := K (chainIndex n m)
  let G := ((UHom.simplex b).tensor (UHom.simplex r)).conj T
    (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm s.1))
  have := quasicategory_rowAlg hπ (fromCanonGamma.obj γ)
    ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K)) ((dropFunctor (n + 1) m).obj K)
  have hG := SSet.range_le_core_ihom G fun k c => T.isEquivalenceEdge_app
    (isEquivalenceEdge_of_mem_pinnedMaps
      (fun _ => isEquivalenceEdge_of_mem_directionObjects) s.2 ((UHom.simplex b).app _ k)
        ((UHom.simplex r).app _ c))
  rw [Published3.Links.Quasicategory.core_eq] at hG
  have e : MonoidalClosed.curry G ≫ (ihom _).map (indexMaps π γ K) =
      MonoidalClosed.curry (((UHom.simplex b).tensor (UHom.simplex r)).conj (chainFamily f hf γ K)
        (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm s.1))) := by
    rw [← MonoidalClosed.curry_natural_right]
    exact congrArg MonoidalClosed.curry ((UHom.conj_comp _ (T := chainFamily f hf γ K) (f := 𝟙 _)
      (fun m x => (hT m x).symm) _).trans (congrArg _ (Category.comp_id _)))
  change _ ∈ (SSet.Subcomplex.range ((ι.app (fromCanonGamma.obj γ)).app (op K))).obj (op r)
  rw [(hι _ K).2]
  refine ⟨_, ⟨⟨SSet.yonedaEquiv (MonoidalClosed.curry G), hG _ ⟨_, rfl⟩⟩, rfl⟩, ?_⟩
  exact congrArg SSet.yonedaEquiv ((congrArg (_ ≫ ·) ((ihom _).map_comp _ _).symm).trans e)

/-- **Extension to the completion.**  A natural family of points of the `Γ`-object of composite
algebras, indexed by the points of `P`, extends to the completion of `P` in the direction of the
chains of maps. -/
theorem exists_classified_trans (hY : IsAlgRows π n Y)
    (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    (U : UTrans (vertexDiagram P ⋙ Functor.const SimplexCategoryᵒᵖ) (toGammaSpace Y)) :
    ∃ U' : UTrans (Canon.GammaSpace.classify (chainIndex n m) P) (toGammaSpace Y),
      ∀ (γ : Canon.SegalGamma) (K : Canon.MultiSimplex (n + 1 + m)) (x : (P.obj (γ, op K)) _⦋0⦌)
        (z : ((Canon.GammaSpace.classify (chainIndex n m) P).obj (γ, op K)) _⦋0⦌),
        z.1 = Canon.ihomVertex (selfSimplex (X := P.levels.obj γ) (chainIndex n m) x) →
          (U'.app (γ, op K)).app (op ⦋0⦌) z = (U.app (γ, op K)).app (op ⦋0⦌) x := by
  obtain ⟨ι, hι⟩ : ∃ ι : Y ⟶ rowsAmbient 𝒱 n, IsAlgRowsEmbedding π ι := hY
  let f (p) (x : (P.obj p) _⦋0⦌) := ((toGammaSpaceMap ι).app p).app (op ⦋0⦌)
    ((U.app p).app (op ⦋0⦌) x)
  have hf ⦃p q : Canon.SegalGamma × (Canon.MultiSimplex (n + 1 + m))ᵒᵖ⦄ (φ : p ⟶ q)
      (x : (P.obj p) _⦋0⦌) : f q ((P.map φ).app _ x) =
        ((toGammaSpace (rowsAmbient 𝒱 n)).map φ).app _ (f p x) :=
    (congrArg (((toGammaSpaceMap ι).app q).app (op ⦋0⦌)) (U.natural φ (op ⦋0⦌) x)).trans
      (congrArg (fun ψ => ψ.app (op ⦋0⦌) ((U.app p).app (op ⦋0⦌) x))
        ((toGammaSpaceMap ι).naturality φ))
  obtain ⟨U', hU'⟩ := (ambientTrans f hf).exists_lift (toGammaSpaceMap ι)
    (fun p => (hι (fromCanonGamma.obj p.1) p.2.unop).1)
    (ambientTrans_mem f hf hι (fun p x => ⟨_, rfl⟩) hπ)
  refine ⟨U', fun γ K x z hz => hι.injective_app (fromCanonGamma.obj γ) (op K)
    ((hU' _ _ z).trans ?_)⟩
  refine (congrArg (((chainFamily f hf γ K).maps (K (chainIndex n m))).app (op ⦋0⦌)) hz).trans ?_
  rw [UHom.maps_app_ihomVertex, conj_chainFamily_selfSimplex]
  exact (homVertexEquiv_eq_yonedaEquiv _).symm.trans (Equiv.apply_symm_apply _ _)

end PrTensor
