import Canon.Other.Proofs.Lemmas.FactorizationHomology.BoundaryAction
import Canon.Other.Proofs.Lemmas.FactorizationHomology.DiscJoining
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Moves

/-!
# The operations of a shifted cocone

The families of discs of a surface, each joined to one labelled disc of the same or another
surface, give values of a cocone on that surface: these values and their renumbering, splitting and
forgetting, which are those of the given cocone with the joined disc moved out of the way.

## Main definitions

* `Canon.DiscJoining.shiftValue`, with `shiftRelabel`, `shiftFuse` and `shiftUnit`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe w v u vE uE uS uU

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {S : Type uS} [TopologicalSpace S] {o : SurfaceOrientation S}
  {U : Type uU} [TopologicalSpace U] {o' : SurfaceOrientation U}

namespace DiscCocone

variable (σ : DiscCocone k A E o) {r : ℕ}

/-- Fusion commutes with transport. -/
theorem transport_fuse {e e' : DiscEmbeddings o (r + 1)} (p : Path e e')
    (q : Path ((DiscConfiguration.pair r).precomp e) ((DiscConfiguration.pair r).precomp e'))
    (h : ∀ t, q t = (DiscConfiguration.pair r).precomp (p t)) (X : Fin (r + 2) → A) :
    σ.value.transport q X ≪≫ DiscValue.fuseAt σ.fuse e' X =
      DiscValue.fuseAt σ.fuse e X ≪≫ σ.value.transport p ((DiscTuple.merge A r).obj X) := by
  obtain rfl : q = p.map (DiscConfiguration.pair r).precomp.continuous := Path.ext (funext h)
  exact Iso.ext (congr_app ((σ.fuse r).hom.naturality (X := FundamentalGroupoid.mk e)
    (Y := FundamentalGroupoid.mk e') (Path.Homotopic.Quotient.mk p)) X)

/-- Forgetting commutes with transport. -/
theorem transport_unit {e e' : DiscEmbeddings o (r + 1)} (p : Path e e')
    (q : Path ((DiscConfiguration.drop r).precomp e) ((DiscConfiguration.drop r).precomp e'))
    (h : ∀ t, q t = (DiscConfiguration.drop r).precomp (p t)) (X : Fin r → A) :
    σ.value.transport q X ≪≫ DiscValue.unitAt σ.unit e' X =
      DiscValue.unitAt σ.unit e X ≪≫ σ.value.transport p (Fin.cons (𝟙_ A) X) := by
  obtain rfl : q = p.map (DiscConfiguration.drop r).precomp.continuous := Path.ext (funext h)
  exact Iso.ext (congr_app ((σ.unit r).hom.naturality (X := FundamentalGroupoid.mk e)
    (Y := FundamentalGroupoid.mk e') (Path.Homotopic.Quotient.mk p)) X)

end DiscCocone

namespace DiscJoining

variable (I : DiscJoining o' o) (σ : DiscCocone k A E o) (a : A) {r : ℕ}

/-- The values with the disc of a joining, labelled by `a`, in front. -/
def shiftValue : DiscValue A E o' := fun r =>
  (FundamentalGroupoid.map (I.join r) ⋙ σ.value (r + 1)) ⋙
    (Functor.whiskeringLeft _ _ E).obj ((DiscTuple.prepend A r).obj a)

omit [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A]
  in
theorem cons_split (X : Fin (r + 2) → A) : (Fin.cons a X : Fin (r + 3) → A) =
    Fin.cons (X 0) (Fin.cons (X 1) (Fin.cons a fun i => X i.succ.succ)) ∘ rotateThree r :=
  funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
theorem merge_split (X : Fin (r + 2) → A) :
    (DiscTuple.merge A (r + 1)).obj
        (Fin.cons (X 0) (Fin.cons (X 1) (Fin.cons a fun i => X i.succ.succ))) =
      (Fin.cons a ((DiscTuple.merge A r).obj X) : Fin (r + 2) → A) ∘ swapFirst r :=
  funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
theorem cons_addUnit (X : Fin r → A) :
    (Fin.cons (𝟙_ A) (Fin.cons a X) : Fin (r + 2) → A) =
      Fin.cons a (Fin.cons (𝟙_ A) X) ∘ swapFirst r :=
  DiscTuple.cons_swapFirst _ _ _

/-- Renumbering beside the joined disc, at one family. -/
def shiftRelabelAt (τ : Equiv.Perm (Fin r)) (e : DiscEmbeddings o' r) (X : Fin r → A) :
    σ.value.obj (I.join r ((DiscConfiguration.relabel τ).precomp e)) (Fin.cons a (X ∘ τ)) ≅
      σ.value.obj (I.join r e) (Fin.cons a X) :=
  σ.move (fixFirst τ) (I.join_relabel τ e) (DiscTuple.cons_fixFirst A a τ X)

/-- Splitting beside the joined disc, at one family. -/
def shiftFuseAt (e : DiscEmbeddings o' (r + 1)) (X : Fin (r + 2) → A) :
    σ.value.obj (I.join (r + 2) ((DiscConfiguration.pair r).precomp e)) (Fin.cons a X) ≅
      σ.value.obj (I.join (r + 1) e) (Fin.cons a ((DiscTuple.merge A r).obj X)) :=
  σ.move (rotateThree r) (I.join_pair e) (cons_split a X) ≪≫
    DiscValue.fuseAt σ.fuse _ _ ≪≫ σ.move (swapFirst r) rfl (merge_split a X)

/-- Forgetting beside the joined disc, at one family. -/
def shiftUnitAt (e : DiscEmbeddings o' (r + 1)) (X : Fin r → A) :
    σ.value.obj (I.join r ((DiscConfiguration.drop r).precomp e)) (Fin.cons a X) ≅
      σ.value.obj (I.join (r + 1) e) (Fin.cons a (Fin.cons (𝟙_ A) X)) :=
  σ.value.cast (I.join_drop e) rfl ≪≫
    DiscValue.unitAt σ.unit _ _ ≪≫ σ.move (swapFirst r) rfl (cons_addUnit a X)

/-- Splitting beside the joined disc commutes with isotopies split alike. -/
theorem transport_shiftFuseAt {e e' : DiscEmbeddings o' (r + 1)}
    (p : Path (I.join (r + 1) e) (I.join (r + 1) e'))
    (q : Path (I.join (r + 2) ((DiscConfiguration.pair r).precomp e))
      (I.join (r + 2) ((DiscConfiguration.pair r).precomp e')))
    (h : ∀ t, q t = (DiscConfiguration.relabel (rotateThree r)).precomp
      ((DiscConfiguration.pair (r + 1)).precomp
        ((DiscConfiguration.relabel (swapFirst r)).precomp (p t))))
    (X : Fin (r + 2) → A) :
    σ.value.transport q (Fin.cons a X) ≪≫ shiftFuseAt I σ a e' X =
      shiftFuseAt I σ a e X ≪≫
        σ.value.transport p (Fin.cons a ((DiscTuple.merge A r).obj X)) := by
  let p₁ := p.map (DiscConfiguration.relabel (swapFirst r)).precomp.continuous
  simp only [shiftFuseAt, Iso.trans_assoc]
  rw [← Iso.trans_assoc, σ.transport_move (rotateThree r)
    (p₁.map (DiscConfiguration.pair (r + 1)).precomp.continuous) q h (I.join_pair e) _
    (cons_split a X), Iso.trans_assoc,
    ← Iso.trans_assoc (σ.value.transport _ _), σ.transport_fuse p₁ _ fun _ => rfl,
    Iso.trans_assoc, σ.transport_move (swapFirst r) p p₁ (fun _ => rfl) rfl _ (merge_split a X)]

/-- Forgetting beside the joined disc commutes with isotopies forgetting alike. -/
theorem transport_shiftUnitAt {e e' : DiscEmbeddings o' (r + 1)}
    (p : Path (I.join (r + 1) e) (I.join (r + 1) e'))
    (q : Path (I.join r ((DiscConfiguration.drop r).precomp e))
      (I.join r ((DiscConfiguration.drop r).precomp e')))
    (h : ∀ t, q t = (DiscConfiguration.drop (r + 1)).precomp
      ((DiscConfiguration.relabel (swapFirst r)).precomp (p t)))
    (X : Fin r → A) :
    σ.value.transport q (Fin.cons a X) ≪≫ shiftUnitAt I σ a e' X =
      shiftUnitAt I σ a e X ≪≫ σ.value.transport p (Fin.cons a (Fin.cons (𝟙_ A) X)) := by
  let p₁ := p.map (DiscConfiguration.relabel (swapFirst r)).precomp.continuous
  simp only [shiftUnitAt, Iso.trans_assoc]
  rw [← Iso.trans_assoc, σ.cast_eq_move, σ.cast_eq_move, σ.transport_move 1
    (p₁.map (DiscConfiguration.drop (r + 1)).precomp.continuous) q
    (fun t => (h t).trans (DiscConfiguration.relabel_one_precomp _).symm),
    Iso.trans_assoc,
    ← Iso.trans_assoc (σ.value.transport _ _), σ.transport_unit p₁ _ fun _ => rfl,
    Iso.trans_assoc, σ.transport_move (swapFirst r) p p₁ (fun _ => rfl) rfl _ (cons_addUnit a X)]

/-- Renumbering of the shifted values. -/
def shiftRelabel (τ : Equiv.Perm (Fin r)) :
    FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp ⋙ shiftValue I σ a r ⋙
      (Functor.whiskeringLeft _ _ E).obj (DiscTuple.relabel A τ) ≅ shiftValue I σ a r :=
  NatIso.ofComponents
    (fun e => NatIso.ofComponents (fun X => shiftRelabelAt I σ a τ e.as X) fun {X Y} f =>
      σ.move_natural (fixFirst τ) _ _ _ (((DiscTuple.prepend A r).obj a).map f)
        (((DiscTuple.prepend A r).obj a).map fun i => f (τ i))
        (Fin.cases ((Category.comp_id _).trans (Category.id_comp _).symm) fun _ =>
          (Category.comp_id _).trans (Category.id_comp _).symm))
    fun {e e'} p => by
      induction p using Quotient.inductionOn with
      | _ p =>
        refine NatTrans.ext (funext fun X => congrArg Iso.hom
          (σ.transport_move (fixFirst τ) (p.map (I.join r).continuous)
            ((p.map (DiscConfiguration.relabel τ).precomp.continuous).map (I.join r).continuous)
            (fun t => I.join_relabel τ (p t)) (I.join_relabel τ e.as) (I.join_relabel τ e'.as)
            (DiscTuple.cons_fixFirst A a τ X)))

/-- Splitting of the shifted values. -/
def shiftFuse (r : ℕ) :
    FundamentalGroupoid.map (DiscConfiguration.pair r).precomp ⋙ shiftValue I σ a (r + 2) ≅
      shiftValue I σ a (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.merge A r) :=
  NatIso.ofComponents
    (fun e => NatIso.ofComponents (fun X => shiftFuseAt I σ a e.as X) fun {X Y} f => by
      let g : (Fin.cons (X 0) (Fin.cons (X 1) (Fin.cons a fun i => X i.succ.succ)) :
          Fin (r + 3) → A) ⟶ Fin.cons (Y 0) (Fin.cons (Y 1) (Fin.cons a fun i => Y i.succ.succ)) :=
        Fin.cases (f 0) (Fin.cases (f 1) (Fin.cases (𝟙 a) fun i => f i.succ.succ))
      show _ ≫ _ ≫ _ ≫ _ = (_ ≫ _ ≫ _) ≫ _
      refine (comp_square (σ.move_natural (rotateThree r) (I.join_pair e.as) _ (cons_split a Y) g
        (((DiscTuple.prepend A (r + 2)).obj a).map f) ?_) ?_).trans (Category.assoc _ _ _).symm
      · refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_)) <;>
          exact (Category.comp_id _).trans (Category.id_comp _).symm
      refine (comp_square (((σ.fuse (r + 1)).hom.app ⟨_⟩).naturality g)
        (σ.move_natural (swapFirst r) rfl _ (merge_split a Y)
          (((DiscTuple.prepend A (r + 1)).obj a).map ((DiscTuple.merge A r).map f)) _ ?_)).trans
        (Category.assoc _ _ _).symm
      refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;>
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
    fun {e e'} p => by
      induction p using Quotient.inductionOn with
      | _ p =>
        suffices h : ∀ X, σ.value.transport
            ((p.map (DiscConfiguration.pair r).precomp.continuous).map (I.join (r + 2)).continuous)
            _ ≪≫
              shiftFuseAt I σ a e'.as X = shiftFuseAt I σ a e.as X ≪≫
                σ.value.transport (p.map (I.join (r + 1)).continuous) _ from
          NatTrans.ext (funext fun X => congrArg Iso.hom (h X))
        exact fun X => transport_shiftFuseAt I σ a (p.map (I.join (r + 1)).continuous) _
          (fun t => I.join_pair (p t)) X

/-- Forgetting in the shifted values. -/
def shiftUnit (r : ℕ) :
    FundamentalGroupoid.map (DiscConfiguration.drop r).precomp ⋙ shiftValue I σ a r ≅
      shiftValue I σ a (r + 1) ⋙ (Functor.whiskeringLeft _ _ E).obj (DiscTuple.addUnit A r) :=
  NatIso.ofComponents
    (fun e => NatIso.ofComponents (fun X => shiftUnitAt I σ a e.as X) fun {X Y} f => by
      let g := ((DiscTuple.prepend A r).obj a).map f
      show _ ≫ _ ≫ _ ≫ _ = (_ ≫ _ ≫ _) ≫ _
      refine (comp_square (σ.value.cast_natural (I.join_drop e.as) g) ?_).trans
        (Category.assoc _ _ _).symm
      refine (comp_square (((σ.unit (r + 1)).hom.app ⟨_⟩).naturality g)
        (σ.move_natural (swapFirst r) rfl _ (cons_addUnit a Y)
          (((DiscTuple.prepend A (r + 1)).obj a).map ((DiscTuple.addUnit A r).map f)) _ ?_)).trans
        (Category.assoc _ _ _).symm
      refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) <;>
        exact (Category.comp_id _).trans (Category.id_comp _).symm)
    fun {e e'} p => by
      induction p using Quotient.inductionOn with
      | _ p =>
        suffices h : ∀ X, σ.value.transport
            ((p.map (DiscConfiguration.drop r).precomp.continuous).map (I.join r).continuous) _ ≪≫
              shiftUnitAt I σ a e'.as X = shiftUnitAt I σ a e.as X ≪≫
                σ.value.transport (p.map (I.join (r + 1)).continuous) _ from
          NatTrans.ext (funext fun X => congrArg Iso.hom (h X))
        exact fun X => transport_shiftUnitAt I σ a (p.map (I.join (r + 1)).continuous) _
          (fun t => I.join_drop (p t)) X

end DiscJoining

end Canon

end
