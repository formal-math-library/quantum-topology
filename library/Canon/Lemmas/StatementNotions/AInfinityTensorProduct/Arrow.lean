/-
The diagram on the cuts of an interval for the linear category with one arrow.
-/
import Canon.Lemmas.StatementNotions.AInfinityCategory.Arrow
import Canon.Lemmas.StatementNotions.AInfinityTensorProduct.Cocycles
import Canon.Lemmas.StatementNotions.AInfinityTensorProduct.Labels
import Canon.Lemmas.StatementNotions.HomotopyColimit.Cocycle

/-!
# Homology in degree one

For the linear category with one arrow, a right module on its first and a left module on its second
object, the homotopy colimit over the cuts of an interval has homology in degree one.

## Main results

* `PLBlob.ArrowCategory.not_exactAt_hocolim`.
-/

open CategoryTheory Limits MonoidalCategory
open ChainFactorization ChainFactorization.hocolim PLBlob.CutDiagram

universe w v u

noncomputable section

namespace PLBlob.ArrowCategory

section

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [HasZeroObject V] [Preadditive V]

theorem isIso_mul {p q r : Prop} (hp : p) (hq : q) (hr : r) : IsIso (mul (V := V) p q r) := by
  rw [mul_eq hp hq hr]
  infer_instance

/-- The multiplication of three unit objects. -/
abbrev mul₃ (p q r : Prop) : ind V p ⊗ ind V q ⊗ ind V r ⟶ ind V True :=
  _ ◁ mul q r True ≫ mul p True True

variable [MonoidalPreadditive V]

/-- On three cuts, exactly one of the two pairs of neighbours counts if the outer pair does. -/
theorem mul₃_second (x y z : Bool) :
    ind V (x = false) ◁ ((α_ _ _ _).inv ≫ mul (x ≤ y) (y ≤ z) (x ≤ z) ▷ ind V (z = true)) ≫
        mul₃ (x = false) (x ≤ z) (z = true) =
      ind V (x = false) ◁ ind V (x ≤ y) ◁ mul (y ≤ z) (z = true) (y = true) ≫
          mul₃ (x = false) (x ≤ y) (y = true) +
        ((α_ _ _ _).inv ≫ mul (x = false) (x ≤ y) (y = false) ▷ _) ≫
          mul₃ (y = false) (y ≤ z) (z = true) := by
  have h0 : ((α_ _ _ _).inv ≫ mul (V := V) (x ≤ y) (y ≤ z) (x ≤ z) ▷ ind V (z = true)) ≫
      mul (x ≤ z) (z = true) True = ind V (x ≤ y) ◁ mul (y ≤ z) (z = true) True ≫
        mul (x ≤ y) True True := by
    rw [Category.assoc, mul_assoc (b := True) fun h h' _ _ => iff_of_true (h.trans h') trivial,
      Iso.inv_hom_id_assoc]
  rw [mul₃, ← MonoidalCategory.whiskerLeft_comp_assoc, h0]
  cases y
  · have h1 := mul_assoc (V := V) (p := x = false) (q := x ≤ false) (s := True)
      (a := false = false) (b := True) (t := True) fun _ _ _ _ => iff_of_true rfl trivial
    rw [mul_eq_zero (r := false = true) (by simp)]
    simp only [MonoidalPreadditive.whiskerLeft_zero, zero_comp, zero_add, Category.assoc, mul₃]
    rw [← whisker_exchange_assoc, h1]
    simp
  · rw [mul_eq_zero (r := true = false) (by simp)]
    simp only [MonoidalPreadditive.zero_whiskerRight, comp_zero, zero_comp, add_zero]
    rw [mul₃, ← MonoidalCategory.whiskerLeft_comp_assoc, eq_self]

end

variable (K : Type w) [CommRing K] (C : Type) [LinearOrder C]

/-- The composition on the pieces between two cuts. -/
def comp (u v w : C × Bool) (_ : u.1 < v.1) (_ : v.1 < w.1) :
    ind (ChainComplex (ModuleCat.{w} K) ℕ) (u.2 ≤ v.2) ⊗ ind _ (v.2 ≤ w.2) ⟶ ind _ (u.2 ≤ w.2) :=
  mul _ _ _

/-- The action on the left module. -/
def leftAct (u v : C × Bool) (_ : u.1 < v.1) :
    ind (ChainComplex (ModuleCat.{w} K) ℕ) (u.2 ≤ v.2) ⊗ ind _ (v.2 = true) ⟶ ind _ (u.2 = true) :=
  mul _ _ _

/-- The action on the right module. -/
def rightAct (u v : C × Bool) (_ : u.1 < v.1) :
    ind (ChainComplex (ModuleCat.{w} K) ℕ) (u.2 = false) ⊗ ind _ (u.2 ≤ v.2) ⟶
      ind _ (v.2 = false) :=
  mul _ _ _

/-- The value of the cocycle at two cuts. -/
def atTwo (u v : C × Bool) (h : u.1 < v.1) :
    pieces (V := ChainComplex (ModuleCat.{w} K) ℕ) (fun u v _ => ind _ (u.2 ≤ v.2))
      (fun v => ind _ (v.2 = true)) (fun u => ind _ (u.2 = false)) [u, v] (pairwise₂ h) ⟶
    ind _ True :=
  mul₃ (u.2 = false) (u.2 ≤ v.2) (v.2 = true)

variable {K C}

theorem atTwo_add (u v w : C × Bool) (h : u.1 < v.1) (h' : v.1 < w.1) :
    glue (comp K C) (leftAct K C) (rightAct K C) [u, v, w] [u, w] (pairwise₃ h h') (by simp)
        (by simp) ≫ atTwo K C u w (h.trans h') =
      glue (comp K C) (leftAct K C) (rightAct K C) [u, v, w] [u, v] (pairwise₃ h h') (by simp)
          (by simp) ≫ atTwo K C u v h +
        glue (comp K C) (leftAct K C) (rightAct K C) [u, v, w] [v, w] (pairwise₃ h h') (by simp)
          (by simp) ≫ atTwo K C v w h' := by
  have := StatementNotions.ChainPairing.monoidalPreadditive (R := K)
  rw [glue_second _ _ _ h h', glue_third _ _ _ h h', glue_first _ _ _ h h']
  exact mul₃_second u.2 v.2 w.2

/-- The cocycle on two cuts, if the first is forgotten. -/
theorem cocycle_forget {u v : C × Bool} (h : u.1 < v.1) {l l' : List (C × Bool)} (hl : l = [u, v])
    (hl' : l' = [v]) (h₁ h₂ h₃) : eqToHom (by subst hl; rfl) ≫
      cocycle (comp K C) (leftAct K C) (rightAct K C) (atTwo K C) l l' h₁ h₂ h₃ =
        atTwo K C u v h := by
  subst hl hl'
  have huv : u ≠ v := fun e => h.ne (congrArg Prod.fst e)
  rw [eqToHom_refl, Category.id_comp, cocycle, dif_neg huv, glue_refl, Category.id_comp]

/-- The cocycle vanishes if the first cut is kept. -/
theorem cocycle_keep {u : C × Bool} {l l' m m' : List (C × Bool)} (hl : l = u :: m)
    (hl' : l' = u :: m') (h₁ h₂ h₃) :
    cocycle (comp K C) (leftAct K C) (rightAct K C) (atTwo K C) l l' h₁ h₂ h₃ = 0 := by
  subst hl hl'
  rw [cocycle, dif_pos rfl]

/-- The diagram vanishes at one cut. -/
theorem isZero_diagram (hc he hs) (t : C) :
    IsZero ((diagram (comp K C) (leftAct K C) (rightAct K C) hc he hs).obj
      (.toDual ⟨{t}, Finset.singleton_nonempty t⟩)) := by
  have := StatementNotions.ChainPairing.monoidalPreadditive (R := K)
  obtain ⟨i⟩ := nonempty_iso_singleton (V := ChainComplex (ModuleCat.{w} K) ℕ)
    (H := fun u v _ => ind _ (u.2 ≤ v.2)) (E := fun v => ind _ (v.2 = true))
    (S := fun u => ind _ (u.2 = false)) t
  refine IsZero.of_iso ((IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun x => ?_)) i
  refine IsZero.eq_of_src ?_ _ _
  cases x
  · exact isZero_tensor_right (isZero_ind (by simp))
  · exact isZero_tensor_left (isZero_ind (by simp))

/-- The homotopy colimit has homology in degree one. -/
theorem not_exactAt_hocolim [Nontrivial K] {s t : C} (hst : s < t) (hc he hs) :
    ¬(hocolim (diagram (comp K C) (leftAct K C) (rightAct K C) hc he hs)).ExactAt 1 := fun h => by
  let F := diagram (comp K C) (leftAct K C) (rightAct K C) hc he hs
  let φ {x y : {x : Finset C // x.Nonempty}ᵒᵈ} (h : x ≤ y) : F.obj x ⟶ ind _ True :=
    cocycleSum (comp K C) (leftAct K C) (rightAct K C) (atTwo K C) (h : y.ofDual.1 ⊆ x.ofDual.1)
      y.ofDual.2
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_cocycle F φ
    (fun h h' => cocycleSum_add _ _ _ _ hc he hs atTwo_add h h' _ _)
    ((isZero_ind_X K True one_ne_zero).eq_of_src _ _)
  let P (r : C) : {x : Finset C // x.Nonempty}ᵒᵈ := .toDual ⟨{r}, Finset.singleton_nonempty r⟩
  let x : {x : Finset C // x.Nonempty}ᵒᵈ := .toDual ⟨{s, t}, Finset.insert_nonempty s {t}⟩
  have hx (r : C) (hr : r = s ∨ r = t) : x ≤ P r :=
    Finset.singleton_subset_iff.2 (show r ∈ {s, t} by simpa using hr)
  let β (q : ({s, t} : Finset C)) : Bool := decide (q.1 = t)
  have hβ : labelled {s, t} β = [(s, false), (t, true)] := by
    simp [labelled_pair hst, β, hst.ne]
  let b : pieces _ _ _ [(s, false), (t, true)] (pairwise₂ hst) ⟶ F.obj x :=
    eqToHom (pieces_congr hβ.symm _ _) ≫ Sigma.ι (summand _ _ _ _) β
  have h1 : b ≫ φ (hx t (.inr rfl)) = atTwo K C (s, false) (t, true) hst :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (ι_cocycleSum _ _ _ _ _ _ _)).trans
      (cocycle_forget hst hβ ((labelled_singleton t _).trans (by simp [β])) _ _ _))
  have h2 : b ≫ φ (hx s (.inl rfl)) = 0 :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((ι_cocycleSum _ _ _ _ _ _ _).trans
      (cocycle_keep (m := [(t, true)]) (m' := []) hβ
        ((labelled_singleton s _).trans (by simp [β, hst.ne])) _ _ _))).trans comp_zero)
  have hd (r hr) : ι₁ F (hx r hr) ≫ (hocolim F).d 1 0 = -ι₀ F x 0 := by
    refine (ι_pair_d_zero F (hx r hr)).trans ?_
    rw [(isZero_diagram hc he hs r).eq_of_tgt (F.map (homOfLE (hx r hr))) 0,
      HomologicalComplex.zero_f, zero_comp, zero_sub]
  have h3 : (b.f 0 ≫ ι₁ F (hx t (.inr rfl)) - b.f 0 ≫ ι₁ F (hx s (.inl rfl))) ≫ Φ = 0 :=
    ((HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp)).1 h).comp_eq_zero
      ((Preadditive.sub_comp ..).trans (sub_eq_zero.2 ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) ((hd t (.inr rfl)).trans (hd s (.inl rfl)).symm)).trans
          (Category.assoc _ _ _).symm)))) hΦ
  rw [Preadditive.sub_comp, Category.assoc, Category.assoc, hΦ', hΦ', ← HomologicalComplex.comp_f,
    ← HomologicalComplex.comp_f, h1, h2, HomologicalComplex.zero_f, sub_zero] at h3
  have : IsIso (atTwo K C (s, false) (t, true) hst) :=
    IsIso.comp_isIso' (@MonoidalCategory.whiskerLeft_isIso _ _ _ _ _ _ _
      (isIso_mul (by simp) rfl trivial)) (isIso_mul rfl trivial trivial)
  have h4 : IsZero ((ind (ChainComplex (ModuleCat.{w} K) ℕ) True).X 0) :=
    (IsZero.iff_id_eq_zero _).2 ((cancel_epi ((atTwo K C (s, false) (t, true) hst).f 0)).1
      ((Category.comp_id _).trans (h3.trans comp_zero.symm)))
  exact not_subsingleton K (ModuleCat.subsingleton_of_isZero
    ((h4.of_iso ((HomologicalComplex.eval _ _ 0).mapIso (isoUnit trivial)).symm).of_iso
      (HomologicalComplex.singleObjXSelf (.down ℕ) 0 (ModuleCat.of K K)).symm))

end PLBlob.ArrowCategory

end
