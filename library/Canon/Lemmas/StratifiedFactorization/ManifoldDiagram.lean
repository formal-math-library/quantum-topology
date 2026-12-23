/-
Diagrams over a manifold with the structures restricted from it.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision
import Canon.InfinityCat.NerveHomotopy
import Canon.Lemmas.ChainFactorization.PushIdentity
import Canon.Lemmas.StratifiedFactorization.ManifoldProperty
import Canon.Lemmas.StratifiedFactorization.UnderlyingMember

/-!
# Diagrams over a manifold

An object of the ∞-category of `B`-manifolds is a family with one member, a singular manifold with
a structure.  A functor `G` to families of singular manifolds with embeddings of all members into
this member gives, by restricting the structure, a map to families of `B`-manifolds; the constant
functor gives the constant map at the manifold.

## Main definitions and results

* `BManifold.onlyMember N`, `BManifold.memberSpace N`, `BManifold.memberStructure N`
* `BManifold.legIncl`: the embedding into the member of a leg to the family of the manifold.
* `BManifold.restrictStructure_const`: the constant functor gives the constant map at the
  manifold.
-/

open CategoryTheory Opposite Simplicial SSet Topology InfinityCat Topology.SnglrFam
open ChainFactorization (restrictStructure)

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  (N : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌)

/-- The index of the only member of an object of the ∞-category of `B`-manifolds. -/
def onlyMember : Fin (familyOf N.1).card :=
  ((markAt (isOverPt_base (forgetOn B P) N.2) 0).obj ⟨⟨(0 : Fin 1)⟩⟩).idx

theorem eq_onlyMember (i : Fin (familyOf N.1).card) : i = onlyMember N := by
  have h : (familyOf N.1).card = 1 := (isOverPt_base (forgetOn B P) N.2).card ⟨0⟩
  exact Fin.ext (by omega)

/-- The singular manifold of an object of the ∞-category of `B`-manifolds. -/
abbrev memberSpace : SnglrInfty :=
  (familyOf N.1).mem (onlyMember N)

theorem forget_theMember :
    (forget B).app (op ⦋0⦌) ((theMember (forgetOn B P)).app _ N).1 =
      snglrNerve.vertex (memberSpace N) :=
  (theMember_comp _ N).trans ((ChainFactorization.eq_vertexOf (C := SnglrInfty) _).trans
    (ChainFactorization.eq_vertexOf (C := SnglrInfty) (snglrNerve.vertex (memberSpace N))).symm)

/-- The structure on the member. -/
def memberStructure : BStructure B (memberSpace N) :=
  ChainFactorization.structureOfVertex ((theMember (forgetOn B P)).app _ N).1 (forget_theMember N)

/-- The member has the property. -/
theorem property_mem (i : Fin (familyOf N.1).card) : P ((familyOf N.1).mem i).space.carrier := by
  have h : P (BManifold.space (B := B) ((theMember (forgetOn B P)).app _ N).1).carrier :=
    (vertex_mem_fullSubcomplex_iff _).1 ((theMember (forgetOn B P)).app _ N).2
  have h' : BManifold.space (B := B) ((theMember (forgetOn B P)).app _ N).1 =
      (memberSpace N).space := congrArg snglrNerve.space (forget_theMember N)
  rw [h'] at h
  exact eq_onlyMember N i ▸ h

/-- The manifolds embedded in the member have the property. -/
theorem property_of_hom [IsManifoldProperty P] {Y : SnglrInfty} (a : Y ⟶ memberSpace N) :
    P Y.space.carrier :=
  IsManifoldProperty.of_isOpenEmbedding (a.2.isOpenEmbedding 0) (property_mem N _)

variable {N} in
/-- A leg to the family of the manifold that sends a member somewhere sends it to the only
member. -/
theorem index_eq_onlyMember {F : SnglrFam} {f : F ⟶ familyOf N.1} {i : Fin F.card}
    (h : ∃ l, HomSimplex.index f i = some l) : HomSimplex.index f i = some (onlyMember N) := by
  obtain ⟨l, hl⟩ := h
  rwa [eq_onlyMember N l] at hl

/-- The embedding of a member in the manifold given by a leg to its family. -/
def legIncl {F : SnglrFam} (f : F ⟶ familyOf N.1) (hf : ∀ i, ∃ l, HomSimplex.index f i = some l)
    (i : Fin F.card) : F.mem i ⟶ memberSpace N :=
  HomSimplex.map f i (onlyMember N) (index_eq_onlyMember (hf i))

/-- The embeddings of legs that form a cocone commute with the morphisms under it. -/
theorem legIncl_comm {F F' : SnglrFam} {a : F ⟶ F'} {f : F ⟶ familyOf N.1}
    {f' : F' ⟶ familyOf N.1} (h : a ≫ f' = f) (hf : ∀ i, ∃ l, HomSimplex.index f i = some l)
    (hf' : ∀ i, ∃ l, HomSimplex.index f' i = some l) :
    ChainFactorization.IsOver a (legIncl N f hf) (legIncl N f' hf') := fun i j hij => by
  subst h
  exact (compMap_eq a f' (index_eq_onlyMember (hf i)) hij (index_eq_onlyMember (hf' j))).symm

/-- An embedding into the member as a morphism of families to that of the manifold. -/
def toMemberHom {Y : SnglrInfty} (a : Y ⟶ memberSpace N) :
    SnglrFam.single Y ⟶ familyOf N.1 :=
  ⟨⟨fun _ => some (onlyMember N), fun _ j _ =>
      (a ≫ eqToHom (congrArg (fun k => ((familyOf N.1).mem k : SnglrInfty))
        (eq_onlyMember N j).symm) : Y ⟶ (familyOf N.1).mem j)⟩,
    fun i i' _ _ _ hne _ => absurd (Subsingleton.elim (α := Fin 1) i i') hne⟩

theorem exists_index_toMemberHom {Y : SnglrInfty} (a : Y ⟶ memberSpace N)
    (i : Fin (SnglrFam.single Y).card) :
    ∃ l, HomSimplex.index (toMemberHom N a) i = some l :=
  ⟨_, rfl⟩

/-- The embedding of the morphism of families of an embedding is that embedding. -/
theorem legIncl_toMemberHom {Y : SnglrInfty} (a : Y ⟶ memberSpace N)
    (i : Fin (SnglrFam.single Y).card) (h) :
    legIncl N (toMemberHom N a) h i = a :=
  Category.comp_id a

/-- Restricted structures depend only on the functor and the embeddings. -/
theorem restrictStructure_congr {D : Type 1} [Category.{0} D] {G G' : D ⥤ SnglrFam} (h : G = G')
    {X : SnglrInfty} {e : ∀ (U : D) (i : Fin (G.obj U).card), (G.obj U).mem i ⟶ X} {he}
    {e' : ∀ (U : D) (i : Fin (G'.obj U).card), (G'.obj U).mem i ⟶ X} {he'}
    (hl : ∀ U, HEq (e U) (e' U)) (g : BStructure B X)
    (hP : ∀ U i, P ((G.obj U).mem i).space.carrier)
    (hP' : ∀ U i, P ((G'.obj U).mem i).space.carrier) :
    restrictStructure G e he g hP = restrictStructure G' e' he' g hP' := by
  subst h
  obtain rfl : e = e' := funext fun U => eq_of_heq (hl U)
  rfl

variable {N} in
/-- Identities carried along an equation of simplices stay identities. -/
theorem legs_cast_eq_id {J : Type} [LinearOrder J] {X : SnglrInfty}
    {S S' : EnrichedFunctor SSet.{0} (SimplicialThickening J) SnglrFam} (h : S = S')
    (P : ChainFactorization.MemberLegs S' X)
    (hP : ∀ a i, (⟨_, P.1 a i⟩ : Σ A : SnglrInfty, A ⟶ X) = ⟨X, 𝟙 X⟩) (a : J)
    (i : Fin (S.obj ⟨a⟩).card) :
    (⟨_, (h ▸ P : ChainFactorization.MemberLegs S X).1 a i⟩ : Σ A : SnglrInfty, A ⟶ X) =
      ⟨X, 𝟙 X⟩ := by
  subst h
  exact hP a i

/-- The embedding of a member by the identity of the family is the identity. -/
theorem sigma_legIncl_id (i : Fin (familyOf N.1).card) (h) :
    (⟨_, legIncl N (𝟙 (familyOf N.1)) h i⟩ : Σ A : SnglrInfty, A ⟶ memberSpace N) =
      ⟨memberSpace N, 𝟙 _⟩ := by
  obtain rfl := eq_onlyMember N i
  rfl

/-- The constant functor at the family of a manifold, with the identity, gives the constant map
at the manifold. -/
theorem restrictStructure_const {D : Type 1} [Category.{0} D] (U₀ : D)
    (h : ∀ i, ∃ l, HomSimplex.index (𝟙 (familyOf N.1) : familyOf N.1 ⟶ familyOf N.1) i = some l)
    (he : ∀ {U U' : D} (a : U ⟶ U'),
      ChainFactorization.IsOver (((Functor.const D).obj (familyOf N.1)).map a)
        (legIncl N (𝟙 _) h) (legIncl N (𝟙 _) h)) :
    restrictStructure ((Functor.const D).obj (familyOf N.1))
        (fun _ => legIncl N (𝟙 (familyOf N.1)) h) (fun a i j hij => he a i j hij)
        (memberStructure N) (fun _ => property_mem N) =
      SSet.const N.1 := by
  let R := restrictStructure ((Functor.const D).obj (familyOf N.1))
    (fun _ => legIncl N (𝟙 (familyOf N.1)) h) (fun a i j hij => he a i j hij) (memberStructure N)
    fun _ => property_mem N
  have e : R = nerveMap ((Functor.const D).obj U₀) ≫ R := by
    refine Eq.trans ?_ (ChainFactorization.restrictStructure_naturality _ _ _ _ _ _).symm
    exact restrictStructure_congr (CategoryTheory.Functor.hext (fun _ => rfl)
      fun _ _ _ => HEq.rfl) (fun _ => HEq.rfl) _ _ _
  refine e.trans ?_
  rw [nerveMap_const]
  refine (const_comp _ _).trans (congrArg SSet.const ?_)
  let k : (nerve D) _⦋0⦌ := nerveEquiv.symm U₀
  have hb : IsOverPt 1 (R.app (op ⦋0⦌) k).base :=
    ⟨fun _ => (isOverPt_base (forgetOn B P) N.2).card ⟨0⟩, fun a b d v i => by
      change some i = _
      exact congrArg some (Fin.ext rfl)⟩
  let z : (fibre (familyProj (forgetOn B P)) (NFin.pt 1) : SSet.{1}) _⦋0⦌ :=
    ⟨R.app (op ⦋0⦌) k, mem_of_isOverPt hb⟩
  refine congrArg Subtype.val
    (theMember_injective (forgetOn B P) _ (a₁ := z) (a₂ := N) (Subtype.ext ?_))
  refine Eq.trans ?_ (ChainFactorization.structureOfVertex_spec _ (forget_theMember N))
  have hm : snglrMarkedNerve.member.app (op ⦋0⦌) (markAt (isOverPt_base (forgetOn B P) z.2) 0) =
      snglrNerve.vertex (memberSpace N) := by
    refine (ChainFactorization.eq_vertexOf (C := SnglrInfty) _).trans
      (Eq.trans ?_ (ChainFactorization.eq_vertexOf (C := SnglrInfty)
        (snglrNerve.vertex (memberSpace N))).symm)
    exact congrArg (fun i => CoherentNerve.vertexOf ((familyOf N.1).mem i : SnglrInfty))
      (eq_onlyMember N _)
  refine lifts_ext (congrArg yonedaEquiv.symm hm) ?_
  refine ChainFactorization.pushBasics_comp_heq (congrArg yonedaEquiv.symm hm) _ (fun d x a => ?_) _
  exact legs_cast_eq_id (J := ULift.{0} (Fin 1))
    (S := snglrMarkedNerve.forget.app (op ⦋0⦌) (markAt (isOverPt_base (forgetOn B P) z.2) 0))
    (forget_markAt (isOverPt_base (forgetOn B P) z.2) 0)
    ((ChainFactorization.chainLegs ((Functor.const D).obj (familyOf N.1))
      (fun _ => legIncl N (𝟙 (familyOf N.1)) h) (fun a i j hij => he a i j hij) (op ⦋0⦌) k).2.comap
        (𝟙 (op ⦋0⦌) : op ⦋0⦌ ⟶ op ⦋0⦌).unop.toOrderHom.uliftMap)
    (fun _ i => sigma_legIncl_id N i h) ((stdSimplex.objEquiv x).toOrderHom.uliftMap a) _

end BManifold

end
