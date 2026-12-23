import Canon.Other.Proofs.FactorizationHomology.MomentMap
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Associativity.Naturality
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.LoopRelations.Homotopies

/-!
# The loop round a puncture and the action

Through a cocone the homotopies of loops round a puncture give two relations of the loop with the
action: beside a disc of `c` the loop of `a` is the loop outside, conjugated by inverse braidings,
and the loop of `a ⊗ b` is the inverse double braiding, the loop of `b` and then that of `a`.

## Main results

* `Canon.MarkedInterval.JoinCoconeIso.loop_join`
* `Canon.MarkedInterval.JoinCoconeIso.loop_tensor`
-/

open CategoryTheory Limits MonoidalCategory Topology

noncomputable section

namespace Canon

universe w v u vE uE uS

namespace DiscEmbeddings

variable {S : Type uS} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  (d : DiscEmbeddings o 1) {r : ℕ}

/-- A path from exchanged discs, with the discs exchanged back. -/
def unswap {x y : DiscEmbeddings
      (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) (r + 2)}
    (p : Path ((DiscConfiguration.relabel (swapFirst r)).precomp x) y) :
    Path x ((DiscConfiguration.relabel (swapFirst r)).precomp y) :=
  (p.map (DiscConfiguration.relabel (swapFirst r)).precomp.continuous).cast
    (d.relabel_swapFirst_relabel_swapFirst x).symm rfl

theorem unswap_trans {x y z : DiscEmbeddings
      (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) (r + 2)}
    (p : Path ((DiscConfiguration.relabel (swapFirst r)).precomp x) y) (q : Path y z) :
    d.unswap (p.trans q) =
      (d.unswap p).trans (q.map (DiscConfiguration.relabel (swapFirst r)).precomp.continuous) := by
  refine Path.ext (funext fun t => ?_)
  simp only [unswap, Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply]
  split_ifs <;> rfl

variable (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)

theorem unswap_motionAt_symm :
    d.unswap (d.punctureInterval.motionAt e).symm = (d.swappedMotion e).symm :=
  Path.ext rfl

theorem unswap_swappedMotion : d.unswap (d.swappedMotion e) = d.punctureInterval.motionAt e :=
  Path.ext (funext fun t => d.relabel_swapFirst_relabel_swapFirst (d.punctureInterval.motionAt e t))

theorem unswap_halfTurnAt_symm :
    d.unswap (d.halfTurnAt e).symm = (d.swappedHalfTurn e).symm :=
  Path.ext rfl

theorem unswap_swappedHalfTurn : d.unswap (d.swappedHalfTurn e) = d.halfTurnAt e :=
  Path.ext (funext fun t => d.relabel_swapFirst_relabel_swapFirst (d.halfTurnAt e t))

end DiscEmbeddings

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {S : Type uS} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  {d : DiscEmbeddings o 1} {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {σ : DiscCocone k A E (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)}
  {r : ℕ}

namespace DiscCocone

/-- Two renumbered moves that exchange two discs are one move. -/
theorem carry_carry {x y z : DiscEmbeddings
      (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) (r + 2)}
    (p : Path ((DiscConfiguration.relabel (swapFirst r)).precomp x) y)
    (q : Path ((DiscConfiguration.relabel (swapFirst r)).precomp y) z)
    {X Y : Fin (r + 2) → A} (h : X ∘ swapFirst r = Y) (h' : Y ∘ swapFirst r = X) :
    σ.carry (swapFirst r) p h ≫ σ.carry (swapFirst r) q h' =
      (σ.value.transport (d.unswap p) X).hom ≫ (σ.value.transport q X).hom := by
  have hs : ∀ W (hX : X = W) (hW : W = X),
      (σ.value.cast (d.relabel_swapFirst_relabel_swapFirst x).symm hX).hom ≫
        (σ.value.transport (p.map (DiscConfiguration.relabel (swapFirst r)).precomp.continuous)
          W).hom ≫ (σ.value.transport q W).hom ≫ (σ.value.cast rfl hW).hom =
        (σ.value.transport (d.unswap p) X).hom ≫ (σ.value.transport q X).hom := by
    rintro W rfl hW
    rw [DiscEmbeddings.unswap, DiscValue.transport_cast]
    simp [DiscValue.cast]
  rw [σ.carry_eq_transport_relabelAt (DiscEmbeddings.swapFirst_mul_swapFirst r) p h
    (d.relabel_swapFirst_relabel_swapFirst x).symm h'.symm]
  simp only [Category.assoc]
  rw [σ.relabelAt_hom_carry]
  exact hs _ h'.symm h'

/-- Two halves of the marked disc fused. -/
def fusePair (σ : DiscCocone k A E (o.restrict (U := {d.centrePoint}ᶜ)
      isClosed_singleton.isOpen_compl))
    (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
    (a b : A) (X : Fin r → A) :
    σ.value.obj ((DiscConfiguration.pair r).precomp (d.punctureInterval.join r e))
        (Fin.cons a (Fin.cons b X)) ≅
      σ.value.obj (d.punctureInterval.join r e) (Fin.cons (a ⊗ b) X) :=
  DiscValue.fuseAt σ.fuse _ (Fin.cons a (Fin.cons b X))

/-- The inverse braiding of a fusion is the clockwise half turn before fusing. -/
theorem fuseAt_braiding_inv
    (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)
    (a b : A) (X : Fin r → A) :
    (σ.fusePair e b a X).hom ≫
        (σ.value.mapIso (d.punctureInterval.join r e) (DiscTuple.consIso (β_ a b) X)).inv =
      σ.carry (swapFirst r) (d.halfTurnAt e).symm (DiscTuple.cons_swapFirst a b X).symm ≫
        (σ.fusePair e a b X).hom := by
  rw [Iso.comp_inv_eq]
  have h : (σ.fusePair e a b X).hom ≫
        (σ.value.mapIso (d.punctureInterval.join r e) (DiscTuple.consIso (β_ a b) X)).hom =
      (σ.value.transport (d.halfTurnAt e) (Fin.cons a (Fin.cons b X))).hom ≫
        (σ.value.cast rfl (DiscTuple.cons_swapFirst a b X)).hom ≫
        (DiscValue.relabelAt (σ.relabel (swapFirst r)) _ (Fin.cons b (Fin.cons a X))).hom ≫
        (σ.fusePair e b a X).hom :=
    congrArg Iso.hom (σ.fuse_braiding (d.punctureInterval.join r e) a b X)
  refine Eq.symm ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans ?_))
  have h₁ : (σ.value.transport (d.halfTurnAt e) (Fin.cons a (Fin.cons b X))).hom ≫
      (σ.value.cast rfl (DiscTuple.cons_swapFirst a b X)).hom ≫
      (DiscValue.relabelAt (σ.relabel (swapFirst r)) _ (Fin.cons b (Fin.cons a X))).hom =
    σ.carry (swapFirst r) (d.swappedHalfTurn e) (DiscTuple.cons_swapFirst b a X).symm := by
    rw [σ.carry_eq_transport_relabelAt (DiscEmbeddings.swapFirst_mul_swapFirst r) _ _
      (d.relabel_swapFirst_relabel_swapFirst _).symm (DiscTuple.cons_swapFirst a b X)]
    have hs : ∀ W (hX : (Fin.cons a (Fin.cons b X) : Fin (r + 2) → A) = W),
        (σ.value.transport (d.halfTurnAt e) _).hom ≫ (σ.value.cast rfl hX).hom =
          (σ.value.cast (d.relabel_swapFirst_relabel_swapFirst _).symm hX).hom ≫
            (σ.value.transport ((d.swappedHalfTurn e).map
              (DiscConfiguration.relabel (swapFirst r)).precomp.continuous) W).hom := by
      rintro W rfl
      rw [← d.unswap_swappedHalfTurn e, DiscEmbeddings.unswap, DiscValue.transport_cast]
      simp [DiscValue.cast]
    exact (reassoc_of% (hs _ (DiscTuple.cons_swapFirst a b X))) _
  rw [reassoc_of% h₁, ← Category.assoc, σ.carry_carry, d.unswap_halfTurnAt_symm e,
    ← DiscValue.transport_inv, Iso.inv_hom_id, Category.id_comp]

end DiscCocone

namespace MarkedInterval.JoinCoconeIso

variable {act : A ⥤ E ⥤ E} (T : JoinCoconeIso d.punctureInterval σ act)
  (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)

/-- The fused pair slid back to the marked disc and the disc pushed off it. -/
def unslide (a b : A) (X : Fin r → A) :
    σ.value.obj (d.punctureInterval.join r e) (Fin.cons (a ⊗ b) X) ⟶
      σ.value.obj (d.punctureInterval.join (r + 1) (d.punctureInterval.join r e))
        (Fin.cons b (Fin.cons a X)) :=
  (σ.fusePair e a b X).inv ≫
    σ.carry (swapFirst r) (d.swappedMotion e) (DiscTuple.cons_swapFirst b a X).symm

theorem slide_eq (a b : A) (X : Fin r → A) :
    slide (σ := σ) e a b X =
      σ.carry (swapFirst r) (d.punctureInterval.motionAt e).symm
          (DiscTuple.cons_swapFirst a b X).symm ≫ (σ.fusePair e a b X).hom :=
  rfl

theorem unslide_slide (a b : A) (X : Fin r → A) :
    unslide (σ := σ) e a b X ≫ slide e a b X = 𝟙 _ := by
  simp only [unslide, slide_eq, Category.assoc]
  rw [← Category.assoc (σ.carry _ _ _), σ.carry_carry, d.unswap_swappedMotion e,
    ← DiscValue.transport_inv, Iso.hom_inv_id, Category.id_comp, Iso.inv_hom_id]

theorem assocIso_inv (a b : A) (X : Fin r → A) :
    (T.assocIso e a b X).inv = (T.comparisonAt e (a ⊗ b) X).hom ≫ unslide e a b X ≫
      (T.comparisonAt _ b _).inv ≫ (act.obj b).map (T.comparisonAt e a X).inv := by
  rw [← cancel_mono (T.assocIso e a b X).hom, Iso.inv_hom_id, assocIso_hom]
  simp only [Category.assoc, Iso.map_inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% unslide_slide (σ := σ) e a b X, Iso.hom_inv_id]

theorem comparisonAt_map (a b : A) (f : a ≅ b) (X : Fin r → A) :
    (T.comparisonAt e b X).inv ≫ (act.map f.inv).app _ =
      (σ.value.mapIso (d.punctureInterval.join r e) (DiscTuple.consIso f X)).inv ≫
        (T.comparisonAt e a X).inv := by
  refine (T.comparisonAt_consIso f.symm X).trans (congrArg (· ≫ _) ?_)
  exact congrArg (fun g => ((σ.value (r + 1)).obj ⟨d.punctureInterval.join r e⟩).map g)
    (funext (Fin.cases rfl fun _ => rfl))

theorem slide_braiding_inv (a c : A) (X : Fin r → A) :
    slide e c a X ≫
        (σ.value.mapIso (d.punctureInterval.join r e) (DiscTuple.consIso (β_ a c) X)).inv =
      σ.carry (swapFirst r) (d.punctureInterval.motionAt e).symm
          (DiscTuple.cons_swapFirst c a X).symm ≫
        σ.carry (swapFirst r) (d.halfTurnAt e).symm (DiscTuple.cons_swapFirst a c X).symm ≫
          (σ.fusePair e a c X).hom := by
  rw [slide_eq, Category.assoc, σ.fuseAt_braiding_inv]

/-- Beside a disc of `c`, the loop of `a` round the puncture is the loop outside the disc,
conjugated by the inverse braidings. -/
theorem loop_join (a c : A) (X : Fin r → A) :
    (T.loopIso (d.punctureInterval.join r e) a (Fin.cons c X)).hom =
      (act.obj a).map (T.comparisonAt e c X).inv ≫ (T.assocIso e c a X).hom ≫
        (act.map (β_ a c).inv).app _ ≫ (T.assocIso e a c X).inv ≫
        (act.obj c).map (T.loopIso e a X).hom ≫ (T.assocIso e a c X).hom ≫
        (act.map (β_ c a).inv).app _ ≫ (T.assocIso e c a X).inv ≫
        (act.obj a).map (T.comparisonAt e c X).hom := by
  simp only [assocIso_hom, T.assocIso_inv, loopIso, Iso.trans_hom, Iso.symm_hom, Functor.map_comp,
    Category.assoc, Iso.map_inv_hom_id_assoc, Iso.map_inv_hom_id,
    Category.comp_id]
  simp only [reassoc_of% T.comparisonAt_map, Iso.inv_hom_id_assoc,
    reassoc_of% T.comparisonAt_transport]
  refine congrArg (_ ≫ ·) ?_
  simp only [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  simp only [Category.assoc]
  rw [reassoc_of% slide_braiding_inv (σ := σ) e a c X,
    reassoc_of% slide_braiding_inv (σ := σ) e c a X]
  simp only [unslide, Category.assoc, Iso.hom_inv_id_assoc]
  have hL : ∀ {W}, (f : σ.value.obj _ _ ⟶ W) →
      σ.carry (swapFirst r) (d.swappedMotion e) (DiscTuple.cons_swapFirst c a X).symm ≫
        (σ.value.transport ((d.punctureLoop e).map (d.punctureInterval.join (r + 1)).continuous)
          (Fin.cons c (Fin.cons a X))).hom ≫ f =
      σ.carry (swapFirst r) ((d.swappedMotion e).trans
          ((d.punctureLoop e).map (d.punctureInterval.join (r + 1)).continuous))
        (DiscTuple.cons_swapFirst c a X).symm ≫ f := fun f => by
    rw [← Category.assoc, σ.carry_transport]
  rw [hL, ← Category.assoc, σ.carry_carry, ← Category.assoc (σ.carry _ _ _), σ.carry_carry,
    σ.carry_carry,
    d.unswap_motionAt_symm, d.unswap_trans, d.unswap_swappedMotion, d.unswap_halfTurnAt_symm]
  rw [σ.value.transport_homotopic (d.homotopic_exchange_outerLoop e)]
  simp only [DiscValue.transport_trans, Category.assoc]

/-- The loop of a tensor product round the puncture is the inverse double braiding followed by the
loops of the two objects, the second first. -/
theorem loop_tensor (a b : A) (X : Fin r → A) :
    (T.loopIso e (a ⊗ b) X).hom =
      (act.map ((β_ b a).inv ≫ (β_ a b).inv)).app _ ≫ (T.assocIso e a b X).inv ≫
        (act.obj b).map (T.comparisonAt e a X).hom ≫
        (T.loopIso (d.punctureInterval.join r e) b (Fin.cons a X)).hom ≫
        (act.obj b).map (T.comparisonAt e a X).inv ≫
        (act.obj b).map (T.loopIso e a X).hom ≫ (T.assocIso e a b X).hom := by
  simp only [assocIso_hom, T.assocIso_inv, loopIso, Iso.trans_hom, Iso.symm_hom, Functor.map_comp,
    NatTrans.comp_app, Category.assoc, Iso.map_inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  simp only [reassoc_of% T.comparisonAt_transport, Iso.inv_hom_id_assoc]
  rw [← cancel_epi (T.comparisonAt e (a ⊗ b) X).inv, Iso.inv_hom_id_assoc,
    reassoc_of% T.comparisonAt_map, reassoc_of% T.comparisonAt_map, Iso.inv_hom_id_assoc]
  simp only [← Category.assoc]
  refine congrArg (· ≫ _) ?_
  simp only [Category.assoc]
  rw [← cancel_epi (σ.fusePair e a b X).hom,
    show (σ.fusePair e a b X).hom ≫ (σ.value.transport (d.punctureLoop e) _).hom = _ from
      σ.fuseAt_transport (d.punctureLoop e) (Fin.cons a (Fin.cons b X))]
  simp only [unslide, slide_eq, reassoc_of% σ.fuseAt_braiding_inv, Category.assoc,
    Iso.hom_inv_id_assoc]
  have hL : σ.carry (swapFirst r) (d.swappedMotion e) (DiscTuple.cons_swapFirst b a X).symm ≫
      (σ.value.transport (d.punctureLoop (d.punctureInterval.join r e))
        (Fin.cons b (Fin.cons a X))).hom ≫
      (σ.value.transport ((d.punctureLoop e).map (d.punctureInterval.join (r + 1)).continuous)
        (Fin.cons b (Fin.cons a X))).hom =
    σ.carry (swapFirst r) (((d.swappedMotion e).trans
          (d.punctureLoop (d.punctureInterval.join r e))).trans
          ((d.punctureLoop e).map (d.punctureInterval.join (r + 1)).continuous))
        (DiscTuple.cons_swapFirst b a X).symm := by
    rw [← Category.assoc, σ.carry_transport, σ.carry_transport]
  rw [reassoc_of% hL, ← Category.assoc (σ.carry _ _ _) (σ.carry _ _ _), σ.carry_carry,
    ← Category.assoc (σ.carry _ _ _) (σ.carry _ _ _), σ.carry_carry, d.unswap_trans, d.unswap_trans,
    d.unswap_swappedMotion, d.unswap_halfTurnAt_symm,
    σ.value.transport_homotopic (d.homotopic_turn_loops e)]
  simp only [DiscValue.transport_trans, Category.assoc]
  rfl

end MarkedInterval.JoinCoconeIso

end Canon

end
