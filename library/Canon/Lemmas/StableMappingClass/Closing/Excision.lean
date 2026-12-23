/-
The coefficient systems of the capping resolution and its excision property.
-/
import Canon.Lemmas.StableMappingClass.Closing.Induced
import Canon.Lemmas.StableMappingClass.Closing.System
import Canon.Lemmas.StableMappingClass.Closing.Systems

/-!
# Excision for a capping system

For a capping system over `Q` and a `Q`-module `M`, the induced chains of `G (p + 1)` over `G p`
(the homology of the last hole pushed in the surface with `p + 1` holes) map to those of `G 0`
over `Q` (the last hole pushed in the closed surface).  `Excision` says that the cones of these
maps are, by keeping one hole at a time, quasi-isomorphic to the products over the holes of the
cone for one hole.
-/

noncomputable section

namespace StableMappingClass.Closing

open Finsupp

/-- An equivariant map along `f` as one to the coefficients pulled back along `f`. -/
@[reducible]
def GHom.toRes {G H : Type} [Group G] [Group H] {f : G →* H} {A : GCx G} {B : GCx H}
    (F : GHom f A B) : GHom (MonoidHom.id G) A (GCx.res f B) where
  hom := F.hom
  equivariant := F.equivariant

/-- A commutative square of equivariant maps gives a map of cones. -/
@[reducible]
def GHom.coneMap {G H : Type} [Group G] [Group H] {f : G →* H} {A B : GCx G} {A' B' : GCx H}
    {F : GHom (MonoidHom.id G) A B} {F' : GHom (MonoidHom.id H) A' B'} (a : GHom f A A')
    (b : GHom f B B') (h : ∀ x, F'.hom.f (a.hom.f x) = b.hom.f (F.hom.f x)) :
    GHom f (GCx.cone F) (GCx.cone F') where
  hom :=
    { f := a.hom.f.prodMap b.hom.f
      comm := fun x => Prod.ext (by
          change a.hom.f (-A.X.d x.1) = -A'.X.d (a.hom.f x.1)
          rw [map_neg, a.hom.comm]) (by
          change b.hom.f (F.hom.f x.1 + B.X.d x.2) =
            F'.hom.f (a.hom.f x.1) + B'.X.d (b.hom.f x.2)
          rw [map_add, h, b.hom.comm]) }
  equivariant g x := Prod.ext (a.equivariant g x.1) (b.equivariant g x.2)

/-- Maps of functions on groups compose. -/
theorem indMap_indMap {G G' G'' : Type} {M M' M'' : Type} [AddCommGroup M] [AddCommGroup M']
    [AddCommGroup M''] (f : G → G') (f' : G' → G'') (F : M →+ M') (F' : M' →+ M'')
    (v : G →₀ M) : indMap f' F' (indMap f F v) = indMap (f' ∘ f) (F'.comp F) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single γ m => simp

namespace CappingSystem

variable {Q : Type} [Group Q] (S : CappingSystem Q)

/-- The semi-simplicial group of a capping system. -/
@[reducible]
def base : SemiGroup where
  G := S.G
  face := S.face
  face_face := S.face_face

/-- The semi-simplicial group with the last hole never filled. -/
@[reducible]
def shift : SemiGroup where
  G p := S.G (p + 1)
  face p i := S.face (p + 1) i.castSucc
  face_face p i j hij := by
    have h := S.face_face (p + 1) i.castSucc j.castSucc (by simpa using hij)
    rwa [Fin.succ_castSucc] at h

/-- A complex with an action of `Q` as a constant system. -/
@[reducible]
def const (B : GCx Q) : CoeffSys S.base where
  K p := GCx.res (S.π p) B
  map p i :=
    { hom := Cx.Hom.id B.X
      equivariant := fun g x => by
        change B.ρ (S.π (p + 1) g) x = B.ρ (S.π p (S.face p i g)) x
        rw [← S.π_face p i]; rfl }
  map_map _ _ _ _ _ := rfl

variable {M : Type} [AddCommGroup M] (μ : Q →* AddMonoid.End M)

/-- The induced chains of `G (p + 1)` over `G p`. -/
@[reducible]
def fibre : CoeffSys S.base where
  K p := induced (S.face p (Fin.last (p + 1))) (μ.comp (S.π p))
  map p i := inducedMap _ _ (S.face (p + 1) i.castSucc) (S.face p i)
    (fun e => by
      have h := S.face_face p i (Fin.last (p + 1)) (Fin.le_last i)
      rw [Fin.succ_last] at h
      exact (DFunLike.congr_fun h e).symm)
    _ _ (AddMonoidHom.id M) fun g m => by
      change μ (S.π (p + 1) g) m = μ (S.π p (S.face p i g)) m
      rw [← S.π_face p i]; rfl
  map_map p i j hij x := by
    refine (chains_comp _ _ x).symm.trans
      ((chains_congr ?_ _ _ (fun v => ?_) x).trans (chains_comp _ _ x))
    · have h := S.face_face (p + 1) i.castSucc j.castSucc (by simpa using hij)
      rwa [Fin.succ_castSucc] at h
    · change indMap (S.face p i) (AddMonoidHom.id M) (indMap (S.face (p + 1) j.succ) _ v) =
        indMap (S.face p j) (AddMonoidHom.id M) (indMap (S.face (p + 1) i.castSucc) _ v)
      rw [indMap_indMap, indMap_indMap, ← MonoidHom.coe_comp, S.face_face p i j hij]
      rfl

/-- The induced chains of `G 0` over `Q`. -/
@[reducible]
def closedFibre : GCx Q := induced (S.π 0) μ

/-- Keeping the last hole, from the induced chains over `G p` to those over `Q`. -/
@[reducible]
def fibreToClosed : CoeffSys.Hom (S.fibre μ) (S.const (S.closedFibre μ)) where
  app p := GHom.toRes (inducedMap _ _ (S.keep (p + 1) (Fin.last (p + 1))) (S.π p)
    (fun e => by
      change S.π 0 (S.keep (p + 1) (Fin.last (p + 1)) e) = S.π p (S.face p (Fin.last (p + 1)) e)
      rw [← MonoidHom.comp_apply, S.π_keep, ← S.π_face p (Fin.last (p + 1))]
      rfl) _ _ (AddMonoidHom.id M) fun _ _ => rfl)
  natural p i x := by
    refine (chains_comp _ _ x).symm.trans (chains_congr ?_ _ _ (fun v => ?_) x)
    · have h := S.keep_face (p + 1) i.castSucc (Fin.last (p + 1))
      rwa [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_last]), Fin.succ_last] at h
    · change indMap (S.π p) (AddMonoidHom.id M) (indMap (S.face p i) _ v) = _
      rw [indMap_indMap, ← MonoidHom.coe_comp, S.π_face p i]
      rfl

/-- The cones of keeping the last hole. -/
@[reducible]
def fibreCone : CoeffSys S.base := CoeffSys.cone (S.fibreToClosed μ)

/-- One copy for each hole of a complex with an action of `G 0`. -/
@[reducible]
def holes (C : GCx (S.G 0)) : CoeffSys S.base where
  K p := GCx.pi fun k : Fin (p + 1) => GCx.res (S.keep p k) C
  map p i :=
    { hom :=
        { f := AddMonoidHom.pi fun k => Pi.evalAddMonoidHom _ (i.succAbove k)
          comm := fun _ => rfl }
      equivariant := fun g x => funext fun k => by
        change C.ρ (S.keep (p + 1) (i.succAbove k) g) (x (i.succAbove k)) =
          C.ρ (S.keep p k (S.face p i g)) (x (i.succAbove k))
        rw [← S.keep_face p i k]; rfl }
  map_map p i j hij x := funext fun k => by
    change x (j.succ.succAbove (i.succAbove k)) = x (i.castSucc.succAbove (j.succAbove k))
    congr 1
    ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
    have hij' : (i : ℕ) ≤ j := hij
    split_ifs <;> simp at * <;> omega

/-- Keeping the hole `k` and the last one, from the cone over `G p` to the cone over `G 0`. -/
@[reducible]
def fibreConeKeep (p : ℕ) (k : Fin (p + 1)) :
    GHom (S.keep p k) ((S.fibreCone μ).K p) ((S.fibreCone μ).K 0) :=
  GHom.coneMap
    (inducedMap _ _ (S.keepLast p k) (S.keep p k)
      (fun e => DFunLike.congr_fun (S.face_one_keepLast p k) e) _ _ (AddMonoidHom.id M)
      fun g m => by
        change μ (S.π p g) m = μ (S.π 0 (S.keep p k g)) m
        rw [← S.π_keep p k]; rfl)
    { hom := Cx.Hom.id _
      equivariant := fun g x => by
        change (S.closedFibre μ).ρ (S.π p g) x = (S.closedFibre μ).ρ (S.π 0 (S.keep p k g)) x
        rw [← S.π_keep p k]; rfl }
    fun x => by
      refine (chains_comp _ _ x).symm.trans (chains_congr ?_ _ _ (fun v => ?_) x)
      · have h1 : S.keep 1 (Fin.last 1) = S.face 0 0 := by
          have h := S.keep_face 0 0 0
          rw [S.keep_zero, MonoidHom.id_comp] at h
          exact h.symm
        rw [h1]
        exact S.face_zero_keepLast p k
      · change indMap (S.π 0) (AddMonoidHom.id M) (indMap (S.keep p k) _ v) = _
        rw [indMap_indMap, ← MonoidHom.coe_comp, S.π_keep p k]
        rfl

/-- Keeping one hole at a time. -/
@[reducible]
def keepHoles : CoeffSys.Hom (S.fibreCone μ) (S.holes ((S.fibreCone μ).K 0)) where
  app p :=
    { hom :=
        { f := AddMonoidHom.pi fun k => (S.fibreConeKeep μ p k).hom.f
          comm := fun x => funext fun k => (S.fibreConeKeep μ p k).hom.comm x }
      equivariant := fun g x => funext fun k => (S.fibreConeKeep μ p k).equivariant g x }
  natural p i x := funext fun k => by
    refine Prod.ext ((chains_comp _ _ x.1).symm.trans (chains_congr ?_ _ _ (fun v => ?_) x.1)) rfl
    · exact S.keepLast_face p i k
    · change indMap (S.keep p k) (AddMonoidHom.id M) (indMap (S.face p i) _ v) = _
      rw [indMap_indMap, ← MonoidHom.coe_comp, S.keep_face p i k]
      rfl

/-- **Excision**: for every module and every number of holes, the cone of keeping the last hole
is quasi-isomorphic to the product over the holes of the cone for one hole. -/
def Excision : Prop :=
  ∀ (M : Type) [AddCommGroup M] (μ : Q →* AddMonoid.End M) (p : ℕ),
    Cx.Qis ((S.keepHoles μ).app p).hom

end CappingSystem

end StableMappingClass.Closing
