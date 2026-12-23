import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Associativity.Carry
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Operations

/-!
# The comparison and the slide as renumbered moves

The comparison of an action at a marked interval takes a renumbered move to the renumbered move
beside the marked disc, and splitting commutes with moves. The associativity of the action is the
comparison of both objects, the slide and the comparison of their tensor product.

## Main definitions

* `Canon.MarkedInterval.JoinCoconeIso.slide`: slide the second marked disc down and fuse the two.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon

universe w v u vE uE uM

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] {E : Type uE}
  [Category.{vE} E] [Preadditive E] [Linear k E] {M : Type uM} [TopologicalSpace M]
  {o : SurfaceOrientation M} {r : ℕ}

namespace DiscCocone

variable (σ : DiscCocone k A E o)

theorem fuseAt_transport {e e' : DiscEmbeddings o (r + 1)} (p : Path e e') (X : Fin (r + 2) → A) :
    (DiscValue.fuseAt σ.fuse e X).hom ≫ (σ.value.transport p _).hom =
      (σ.value.transport (p.map (DiscConfiguration.pair r).precomp.continuous) X).hom ≫
        (DiscValue.fuseAt σ.fuse e' X).hom :=
  (congrArg Iso.hom (σ.transport_fuse p _ (fun _ => rfl) X)).symm

theorem cast_transport {x y : DiscEmbeddings o r} (p : Path x y) {X Y : Fin r → A} (h : X = Y) :
    (σ.value.cast rfl h).hom ≫ (σ.value.transport p Y).hom =
      (σ.value.transport p X).hom ≫ (σ.value.cast rfl h).hom := by
  subst h
  simp [DiscValue.cast]

theorem cast_transport_cast {x y : DiscEmbeddings o r} (p : Path x y) {X Y : Fin r → A}
    (h : X = Y) (h' : Y = X) :
    (σ.value.cast rfl h).hom ≫ (σ.value.transport p Y).hom ≫ (σ.value.cast rfl h').hom =
      (σ.value.transport p X).hom := by
  subst h
  simp [DiscValue.cast]

theorem relabelAt_hom_carry {x y : DiscEmbeddings o r} (τ : Equiv.Perm (Fin r))
    (p : Path ((DiscConfiguration.relabel τ).precomp x) y) {X Y : Fin r → A} (h : X ∘ τ = Y) :
    (DiscValue.relabelAt (σ.relabel τ) x X).hom ≫ σ.carry τ p h =
      (σ.value.transport p (X ∘ τ)).hom ≫ (σ.value.cast rfl h).hom :=
  Iso.hom_inv_id_assoc _ _

/-- An identification followed by a renumbering is a renumbered move. -/
theorem cast_relabelAt_eq_carry {x y : DiscEmbeddings o r} (τ : Equiv.Perm (Fin r))
    {X Y : Fin r → A}
    (he : x = (DiscConfiguration.relabel τ).precomp y) (hX : X = Y ∘ τ) :
    (σ.value.cast he hX).hom ≫ (DiscValue.relabelAt (σ.relabel τ) y Y).hom =
      σ.carry τ⁻¹ ((Path.refl y).cast
          ((congrArg _ he).trans (DiscConfiguration.relabel_symm_precomp τ y)) rfl)
        ((congrArg (· ∘ ⇑τ⁻¹) hX).trans (funext fun i => congrArg Y (τ.apply_symm_apply i))) := by
  subst he hX
  simpa [DiscValue.cast] using σ.relabelAt_eq_carry τ y Y

/-- An identification followed by the inverse of a renumbering is a renumbered move. -/
theorem carry_refl {x y : DiscEmbeddings o r} (τ : Equiv.Perm (Fin r))
    (he : (DiscConfiguration.relabel τ).precomp x = y) {X Y : Fin r → A} (hX : X ∘ τ = Y) :
    σ.carry τ ((Path.refl y).cast he rfl) hX =
      (DiscValue.relabelAt (σ.relabel τ) x X).inv ≫ (σ.value.cast he hX).hom := by
  subst he hX
  simp [carry, DiscValue.transport_refl, DiscValue.cast]

theorem carry_transport {x y z : DiscEmbeddings o r} (τ : Equiv.Perm (Fin r))
    (p : Path ((DiscConfiguration.relabel τ).precomp x) y) (q : Path y z) {X Y : Fin r → A}
    (h : X ∘ τ = Y) :
    σ.carry τ p h ≫ (σ.value.transport q Y).hom = σ.carry τ (p.trans q) h := by
  subst h
  simp [carry, DiscValue.transport_trans, DiscValue.cast]

/-- For an involution a renumbered move is a move followed by a renumbering. -/
theorem carry_eq_transport_relabelAt {x y : DiscEmbeddings o r} {τ : Equiv.Perm (Fin r)}
    (hτ : τ * τ = 1) (p : Path ((DiscConfiguration.relabel τ).precomp x) y) {X Y : Fin r → A}
    (h : X ∘ τ = Y)
    (he : x = (DiscConfiguration.relabel τ).precomp ((DiscConfiguration.relabel τ).precomp x))
    (hX : X = Y ∘ τ) :
    σ.carry τ p h = (σ.value.cast he hX).hom ≫
      (σ.value.transport (p.map (DiscConfiguration.relabel τ).precomp.continuous) (Y ∘ τ)).hom ≫
        (DiscValue.relabelAt (σ.relabel τ) y Y).hom := by
  subst h
  have hi : (DiscValue.relabelAt (σ.relabel τ) x X).inv =
      (σ.value.cast he hX).hom ≫ (DiscValue.relabelAt (σ.relabel τ) _ (X ∘ τ)).hom := by
    rw [σ.cast_relabelAt_eq_carry τ he hX]
    refine Eq.trans ?_ (σ.carry_eq_of_homotopic (eq_inv_of_mul_eq_one_left hτ)
      (p := (Path.refl _).cast (rfl : (DiscConfiguration.relabel τ).precomp x = _) rfl)
      (Path.Homotopic.refl _) rfl _)
    rw [σ.carry_refl τ rfl rfl]
    simp [DiscValue.cast]
  rw [σ.relabelAt_natural, reassoc_of% hi.symm, carry]
  simp [DiscValue.cast]

theorem fuseAt_cast_transport {e e' y : DiscEmbeddings o (r + 1)} (he : e = e') (q : Path e' y)
    (X : Fin (r + 2) → A) {W : Fin (r + 1) → A} (hX : (DiscTuple.merge A r).obj X = W) :
    (DiscValue.fuseAt σ.fuse e X).hom ≫ (σ.value.cast he hX).hom ≫ (σ.value.transport q W).hom =
      (σ.value.transport ((q.map (DiscConfiguration.pair r).precomp.continuous).cast
          (congrArg _ he) rfl) X).hom ≫
        (DiscValue.fuseAt σ.fuse y X).hom ≫ (σ.value.cast rfl hX).hom := by
  subst he hX
  rw [Path.cast_rfl_rfl, ← reassoc_of% σ.fuseAt_transport q X]
  simp [DiscValue.cast]

end DiscCocone

namespace MarkedInterval.JoinCoconeIso

variable {I : MarkedInterval o} {σ : DiscCocone k A E o} {act : A ⥤ E ⥤ E}
  (T : JoinCoconeIso I σ act)

theorem comparisonAt_transport {e e' : DiscEmbeddings o r} (p : Path e e') (c : A)
    (X : Fin r → A) :
    (act.obj c).map (σ.value.transport p X).hom ≫ (T.comparisonAt e' c X).hom =
      (T.comparisonAt e c X).hom ≫
        (σ.value.transport (p.map (I.join r).continuous) (Fin.cons c X)).hom :=
  congrArg (fun t => t.app X) (((T.comparison r).hom.app c).naturality (X := ⟨e⟩) (Y := ⟨e'⟩)
    (Path.Homotopic.Quotient.mk p))

theorem comparisonAt_act {e : DiscEmbeddings o r} {a b : A} (f : a ⟶ b) (X : Fin r → A) :
    (act.map f).app _ ≫ (T.comparisonAt e b X).hom =
      (T.comparisonAt e a X).hom ≫
        ((σ.value (r + 1)).obj ⟨I.join r e⟩).map (((DiscTuple.prepend A r).map f).app X) :=
  congrArg (fun t => (t.app ⟨e⟩).app X) ((T.comparison r).hom.naturality f)

theorem comparisonAt_consIso {e : DiscEmbeddings o r} {a b : A} (f : a ≅ b) (X : Fin r → A) :
    (T.comparisonAt e a X).inv ≫ (act.map f.hom).app _ =
      (σ.value.mapIso (I.join r e) (DiscTuple.consIso f X)).hom ≫ (T.comparisonAt e b X).inv := by
  refine (Iso.inv_comp_eq _).2 (Eq.trans ?_ (Category.assoc _ _ _))
  refine (Iso.eq_comp_inv _).2 ((T.comparisonAt_act f.hom X).trans ?_)
  exact congrArg (fun g => _ ≫ ((σ.value (r + 1)).obj ⟨I.join r e⟩).map g)
    (funext (Fin.cases rfl fun _ => rfl))

/-- The comparison takes a renumbered move to the renumbered move beside the marked disc. -/
theorem comparisonAt_carry {x y : DiscEmbeddings o r} (τ : Equiv.Perm (Fin r))
    (p : Path ((DiscConfiguration.relabel τ).precomp x) y) (c : A) {X Y : Fin r → A}
    (h : X ∘ τ = Y) :
    (act.obj c).map (σ.carry τ p h) ≫ (T.comparisonAt y c Y).hom =
      (T.comparisonAt x c X).hom ≫ σ.carry (fixFirst τ)
        ((p.map (I.join r).continuous).cast (I.join_relabel τ x).symm rfl)
        ((DiscTuple.cons_fixFirst A c τ X).symm.trans
          (congrArg (fun W => (Fin.cons c W : Fin (r + 1) → A)) h)) := by
  subst h
  have hr := congrArg Iso.hom (T.comparison_relabel τ x c X)
  simp only [Iso.trans_hom, Functor.mapIso_hom] at hr
  have hr' : (act.obj c).map (DiscValue.relabelAt (σ.relabel τ) x X).inv ≫
      (T.comparisonAt ((DiscConfiguration.relabel τ).precomp x) c (X ∘ τ)).hom =
    (T.comparisonAt x c X).hom ≫
      (DiscValue.relabelAt (σ.relabel (fixFirst τ)) (I.join r x) (Fin.cons c X)).inv ≫
        (σ.value.cast (I.join_relabel τ x) (DiscTuple.cons_fixFirst A c τ X)).inv := by
    rw [← cancel_epi ((act.obj c).map (DiscValue.relabelAt (σ.relabel τ) x X).hom),
      ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
    refine ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hr).trans ?_)).symm
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
    exact Iso.hom_inv_id _
  have hc : (σ.value.cast (rfl : y = y) (rfl : X ∘ τ = X ∘ τ)).hom = 𝟙 _ := rfl
  rw [DiscCocone.carry, hc, Category.comp_id, Functor.map_comp, Category.assoc,
    T.comparisonAt_transport, reassoc_of% hr', DiscCocone.carry, DiscValue.transport_cast]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  generalize (DiscTuple.cons_fixFirst A c τ X) = hX
  generalize hP : p.map (I.join r).continuous = P
  clear hP
  revert hX
  generalize (Fin.cons c X : Fin (r + 1) → A) ∘ fixFirst τ = W
  rintro rfl
  simp [DiscValue.cast]

omit [Preadditive E] in
theorem regroup {P Q Q' R R' U V : E} (a : P ⟶ Q) {c : Q ⟶ Q'} {t : Q' ⟶ R} {t' : Q ⟶ R'}
    {c' : R' ⟶ R} (f : R ⟶ U) (g : U ⟶ V) (h : c ≫ t = t' ≫ c') :
    a ≫ c ≫ t ≫ f ≫ g = ((a ≫ t' ≫ c') ≫ f) ≫ g := by
  simp only [Category.assoc]
  rw [reassoc_of% h]

/-- The slide of the marked disc of the first object down beside that of the second, and their
fusion. -/
def slide (e : DiscEmbeddings o r) (a b : A) (X : Fin r → A) :
    σ.value.obj (I.join (r + 1) (I.join r e)) (Fin.cons b (Fin.cons a X)) ⟶
      σ.value.obj (I.join r e) (Fin.cons (a ⊗ b) X) :=
  σ.carry (swapFirst r) (I.motionAt e).symm (DiscTuple.cons_swapFirst a b X).symm ≫
    (DiscValue.fuseAt σ.fuse _ (Fin.cons a (Fin.cons b X))).hom

theorem assocIso_hom (e : DiscEmbeddings o r) (a b : A) (X : Fin r → A) :
    (T.assocIso e a b X).hom = (act.obj b).map (T.comparisonAt e a X).hom ≫
      (T.comparisonAt _ b _).hom ≫ slide e a b X ≫ (T.comparisonAt e (a ⊗ b) X).inv := by
  simp only [assocIso, slide, DiscCocone.carry, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    DiscValue.transport_inv]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (regroup _ _ _
    (σ.cast_transport (I.motionAt e).symm (DiscTuple.cons_swapFirst a b X).symm)))

end MarkedInterval.JoinCoconeIso

end Canon

end
