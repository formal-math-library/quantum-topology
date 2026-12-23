import Canon.Other.Proofs.FactorizationHomology.BoundaryAction

/-!
# Renumbering and moving discs at once

In a cocone, the inverse of a renumbering followed by the transport along an isotopy is one kind of
map, closed under composition. Renumberings, transports and the identifications of equal values are
of this kind, so a composite of them is determined by its permutation and its class of isotopies.

## Main definitions

* `Canon.DiscCocone.carry`: renumber and move.
* `Canon.DiscConfiguration.carryPath`: the isotopy of two such maps one after the other.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon

universe w v u vE uE uM

variable {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M} {r : ℕ}

namespace DiscValue

variable {A : Type u} [Category.{v} A] {E : Type uE} [Category.{vE} E] (V : DiscValue A E o)
  {e e' e'' : DiscEmbeddings o r}

theorem transport_hom (p : Path e e') (X : Fin r → A) :
    (V.transport p X).hom = ((V r).map (X := ⟨e⟩) (Y := ⟨e'⟩)
      (Path.Homotopic.Quotient.mk p)).app X :=
  rfl

theorem transport_homotopic {p q : Path e e'} (h : p.Homotopic q) (X : Fin r → A) :
    (V.transport p X).hom = (V.transport q X).hom := by
  rw [transport_hom, transport_hom]
  exact congrArg (fun f => ((V r).map (X := ⟨e⟩) (Y := ⟨e'⟩) f).app X) (Quotient.sound h)

theorem transport_refl (e : DiscEmbeddings o r) (X : Fin r → A) :
    (V.transport (Path.refl e) X).hom = 𝟙 _ :=
  congrArg (fun f => f.app X) ((V r).map_id ⟨e⟩)

theorem transport_trans (p : Path e e') (q : Path e' e'') (X : Fin r → A) :
    (V.transport (p.trans q) X).hom = (V.transport p X).hom ≫ (V.transport q X).hom :=
  (congrArg (fun f => f.app X) ((V r).map_comp (X := ⟨e⟩) (Y := ⟨e'⟩) (Z := ⟨e''⟩)
    (Path.Homotopic.Quotient.mk p) (Path.Homotopic.Quotient.mk q))).trans (NatTrans.comp_app _ _ _)

theorem transport_inv (p : Path e e') (X : Fin r → A) :
    (V.transport p X).inv = (V.transport p.symm X).hom := by
  refine Iso.inv_ext ?_
  rw [← transport_trans, transport_homotopic V (Path.Homotopic.trans_symm p), transport_refl]

theorem transport_cast {x y : DiscEmbeddings o r} (p : Path e e') (hx : x = e) (hy : y = e')
    (X : Fin r → A) :
    (V.transport (p.cast hx hy) X).hom =
      (V.cast hx rfl).hom ≫ (V.transport p X).hom ≫ (V.cast hy.symm rfl).hom := by
  subst hx hy
  simp [DiscValue.cast]

end DiscValue

namespace DiscConfiguration

theorem relabel_symm_precomp (τ : Equiv.Perm (Fin r)) (y : DiscEmbeddings o r) :
    (relabel τ⁻¹).precomp ((relabel τ).precomp y) = y := by
  rw [← relabel_mul_precomp, mul_inv_cancel, relabel_one_precomp]

/-- An isotopy renumbered and followed by another one. -/
def carryPath {x y z : DiscEmbeddings o r} (τ τ' : Equiv.Perm (Fin r))
    (p : Path ((relabel τ).precomp x) y) (p' : Path ((relabel τ').precomp y) z) :
    Path ((relabel (τ * τ')).precomp x) z :=
  ((p.map (relabel τ').precomp.continuous).cast (relabel_mul_precomp τ τ' x) rfl).trans p'

end DiscConfiguration

namespace DiscCocone

open DiscConfiguration

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] {E : Type uE}
  [Category.{vE} E] [Preadditive E] [Linear k E] (σ : DiscCocone k A E o)
  {x y z : DiscEmbeddings o r} {X Y Z : Fin r → A}

/-- Discs renumbered and then moved. -/
def carry (τ : Equiv.Perm (Fin r)) (p : Path ((DiscConfiguration.relabel τ).precomp x) y)
    (h : X ∘ τ = Y) :
    σ.value.obj x X ⟶ σ.value.obj y Y :=
  (DiscValue.relabelAt (σ.relabel τ) x X).inv ≫ (σ.value.transport p (X ∘ τ)).hom ≫
    (σ.value.cast rfl h).hom

theorem relabelAt_natural (τ : Equiv.Perm (Fin r)) (p : Path x y) (X : Fin r → A) :
    (σ.value.transport (p.map (DiscConfiguration.relabel τ).precomp.continuous) (X ∘ τ)).hom ≫
        (DiscValue.relabelAt (σ.relabel τ) y X).hom =
      (DiscValue.relabelAt (σ.relabel τ) x X).hom ≫ (σ.value.transport p X).hom :=
  congrArg (fun f => f.app X)
    ((σ.relabel τ).hom.naturality (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk p))

/-- One renumbering and move after another is one. -/
theorem carry_comp (τ τ' : Equiv.Perm (Fin r))
    (p : Path ((DiscConfiguration.relabel τ).precomp x) y)
    (p' : Path ((DiscConfiguration.relabel τ').precomp y) z) (h : X ∘ τ = Y) (h' : Y ∘ τ' = Z) :
    σ.carry τ p h ≫ σ.carry τ' p' h' =
      σ.carry (τ * τ') (carryPath τ τ' p p') (by rw [← h', ← h]; rfl) := by
  subst h h'
  have hm := congrArg Iso.hom (σ.relabel_mul τ τ' x X)
  simp only [Iso.trans_hom] at hm
  have hn := σ.relabelAt_natural τ' p (X ∘ τ)
  have hn' : (σ.value.transport p (X ∘ τ)).hom ≫
      (DiscValue.relabelAt (σ.relabel τ') y (X ∘ τ)).inv =
    (DiscValue.relabelAt (σ.relabel τ') _ (X ∘ τ)).inv ≫
      (σ.value.transport (p.map (DiscConfiguration.relabel τ').precomp.continuous)
        ((X ∘ τ) ∘ τ')).hom := by
    rw [Iso.comp_inv_eq, Category.assoc, hn, Iso.inv_hom_id_assoc]
  have hi : (DiscValue.relabelAt (σ.relabel (τ * τ')) x X).inv ≫
      (σ.value.cast (relabel_mul_precomp τ τ' x) (rfl : (X ∘ τ) ∘ τ' = (X ∘ τ) ∘ τ')).hom =
      (DiscValue.relabelAt (σ.relabel τ) x X).inv ≫
        (DiscValue.relabelAt (σ.relabel τ') _ (X ∘ τ)).inv := by
    refine (Iso.inv_comp_eq _).2 (Eq.trans ?_ (congrArg (· ≫ _) hm.symm))
    refine Eq.symm ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)))
    simp
  have hc : ∀ {e : DiscEmbeddings o r} (T : Fin r → A),
      (σ.value.cast (rfl : e = e) (rfl : T = T)).hom = 𝟙 _ := fun _ => rfl
  simp only [carry, carryPath, DiscValue.transport_trans, DiscValue.transport_cast, Category.assoc,
    hc, Category.comp_id]
  rw [reassoc_of% hn', ← reassoc_of% hi]
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _).symm))

/-- Renumbering and moving along homotopic isotopies agree. -/
theorem carry_eq_of_homotopic {τ τ' : Equiv.Perm (Fin r)} (hτ : τ = τ')
    {p : Path ((DiscConfiguration.relabel τ).precomp x) y}
    {p' : Path ((DiscConfiguration.relabel τ').precomp x) y}
    (hp : p.Homotopic (p'.cast (by rw [hτ]) rfl)) (h : X ∘ τ = Y) (h' : X ∘ τ' = Y) :
    σ.carry τ p h = σ.carry τ' p' h' := by
  subst hτ
  rw [Path.cast_rfl_rfl] at hp
  simp only [carry, σ.value.transport_homotopic hp]

/-- A transport is of this kind. -/
theorem transport_eq_carry (p : Path x y) (X : Fin r → A) :
    (σ.value.transport p X).hom =
      σ.carry 1 (p.cast (relabel_one_precomp x) rfl) (rfl : X ∘ _ = X) := by
  have h1 := congrArg Iso.inv (σ.relabel_one x X)
  simp only [carry, DiscValue.transport_cast, h1]
  simp [DiscValue.cast]
  erw [eqToHom_trans, eqToHom_refl, Category.comp_id]
  all_goals rfl

/-- An identification of values is of this kind. -/
theorem cast_eq_carry (h : x = y) (hX : X = Y) :
    (σ.value.cast h hX).hom = σ.carry 1
      ((Path.refl y).cast ((relabel_one_precomp x).trans h) rfl)
      ((Function.comp_id X).trans hX) := by
  subst h hX
  refine Eq.trans ?_ (σ.transport_eq_carry (Path.refl x) X)
  rw [DiscValue.transport_refl]
  simp [DiscValue.cast]

/-- A renumbering is of this kind. -/
theorem relabelAt_eq_carry (τ : Equiv.Perm (Fin r)) (y : DiscEmbeddings o r) (X : Fin r → A) :
    (DiscValue.relabelAt (σ.relabel τ) y X).hom =
      σ.carry τ⁻¹ ((Path.refl y).cast (relabel_symm_precomp τ y) rfl)
        (funext fun i => congrArg X (τ.apply_symm_apply i) : (X ∘ τ) ∘ ⇑τ⁻¹ = X) := by
  have h : σ.carry τ ((Path.refl _).cast rfl rfl) (rfl : X ∘ τ = X ∘ τ) =
      (DiscValue.relabelAt (σ.relabel τ) y X).inv := by
    simp [carry, DiscValue.transport_refl, DiscValue.cast]
  rw [← cancel_epi (DiscValue.relabelAt (σ.relabel τ) y X).inv, Iso.inv_hom_id, ← h, carry_comp]
  refine Eq.trans ?_ (σ.carry_eq_of_homotopic (mul_inv_cancel τ).symm
    (p := (Path.refl y).cast (relabel_one_precomp y) rfl) ?_ (Function.comp_id X) _)
  · exact (σ.cast_eq_carry rfl rfl).symm.trans (by simp [DiscValue.cast]) |>.symm
  · refine ⟨(Path.Homotopy.refl _).cast rfl ?_⟩
    ext t
    simp [carryPath, Path.trans_apply, relabel_symm_precomp]

end DiscCocone

end Canon

end
