import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.ForgetPoints
import Canon.Lemmas.MainEquivalence.DegreeParts.Proofs.StrataDetection
import Canon.Lemmas.MainEquivalence.DegreeParts.TrivialActions
import Canon.Lemmas.MainEquivalence.Quotients.Proofs.ColourQuotient

/-!
# Actions that are trivial on the strata

The permutations of the labels act on a sheaf near tuples of points.  If a permutation moves the
sheaf trivially on the strata of the diagonals that it fixes, then it does so on the diagonals
themselves: an automorphism of finite order that is the identity on all strata is the identity,
since the sum of its powers is invertible there.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.MainEquivalence.eq_one_of_strata`: automorphisms of finite order.
* `SatakeTheory.MainEquivalence.exists_map_move_spreadDiagonal`: moves.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral SatakeTheory SatakeTheory.Tori SatakeTheory.CoarseFunctor
open InfinityCat.Operators (isEquivalence_underlyingToColours)

namespace SatakeTheory.MainEquivalence

section Powers

variable {B C : Type*} [Category* B] [Category* C] {H : Type*} [Group H] {P : H → C ⥤ C}
  {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)}

/-- The automorphisms that an action gives after a functor that does not see it. -/
theorem ActedObject.map_move_mul (c : ActedObject P hP) {t : C ⥤ B} {σ τ ρ : H} (hρ : σ * τ = ρ)
    (hσ : P σ ⋙ t = t) (hτ : P τ ⋙ t = t) (h : P ρ ⋙ t = t) :
    (t.map (c.move σ).hom ≫ eqToHom (Functor.congr_obj hσ c.obj)) ≫
      t.map (c.move τ).hom ≫ eqToHom (Functor.congr_obj hτ c.obj) =
        t.map (c.move ρ).hom ≫ eqToHom (Functor.congr_obj h c.obj) := by
  subst hρ
  have h' := Functor.congr_hom hσ (c.move τ).hom
  simp only [Functor.comp_obj, Functor.comp_map] at h'
  simp [c.move_mul, restrictArrow, h', eqToHom_map]

/-- Elements of finite order give automorphisms of finite order. -/
theorem ActedObject.exists_pow_eq_one (c : ActedObject P hP) {t : C ⥤ B} {σ : H}
    (hσ : IsOfFinOrder σ) (h : P σ ⋙ t = t) : ∃ N ≠ 0, (show End (t.obj c.obj) from
      t.map (c.move σ).hom ≫ eqToHom (Functor.congr_obj h c.obj)) ^ N = 1 := by
  have key (j : ℕ) : ∃ h' : P (σ ^ (j + 1)) ⋙ t = t, (show End (t.obj c.obj) from
      t.map (c.move σ).hom ≫ eqToHom (Functor.congr_obj h c.obj)) ^ (j + 1) =
        t.map (c.move (σ ^ (j + 1))).hom ≫ eqToHom (Functor.congr_obj h' c.obj) := by
    induction j with
    | zero =>
      have e : σ ^ (0 + 1) = σ := pow_one σ
      rw [e]
      exact ⟨h, pow_one _⟩
    | succ j ih =>
      obtain ⟨h', e⟩ := ih
      have h'' : P (σ ^ (j + 1 + 1)) ⋙ t = t := by
        rw [pow_succ, ← hP, Functor.assoc, h', h]
      refine ⟨h'', ?_⟩
      rw [pow_succ, e]
      exact c.map_move_mul (pow_succ' σ _).symm h h' h''
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hσ.orderOf_pos.ne'
  obtain ⟨h', e⟩ := key N
  refine ⟨N + 1, N.succ_ne_zero, e.trans ?_⟩
  have e' := c.map_move_mul (τ := σ ^ (N + 1)) (σ := σ ^ (N + 1)) (ρ := σ ^ (N + 1))
    (by rw [← Nat.succ_eq_add_one, ← hN, pow_orderOf_eq_one, mul_one]) h' h' h'
  exact (cancel_epi _).1 (e'.trans (Category.comp_id _).symm)

/-- **Functors that detect automorphisms of finite order** detect trivial actions. -/
theorem ActedObject.exists_map_move_eq_of_detects (c : ActedObject P hP) {t : C ⥤ B} {σ : H}
    (hσ : IsOfFinOrder σ) (h : P σ ⋙ t = t) {I : Type*} {D : I → Type*} [∀ i, Category* (D i)]
    (F : ∀ i, B ⥤ D i) (hF : ∀ {Z : B} {x : End Z} {N : ℕ}, N ≠ 0 → x ^ N = 1 →
      (∀ i, (F i).map x = 𝟙 _) → x = 1)
    (h' : ∀ i, ∃ d, (t ⋙ F i).map (c.move σ).hom = eqToHom d) :
    ∃ d, t.map (c.move σ).hom = eqToHom d := by
  obtain ⟨N, hN, e⟩ := c.exists_pow_eq_one hσ h
  refine ⟨(Functor.congr_obj h c.obj).symm, ?_⟩
  rw [← cancel_mono (eqToHom (Functor.congr_obj h c.obj))]
  refine (hF hN e fun i => ?_).trans (by simp)
  obtain ⟨d, hd⟩ := h' i
  exact (Functor.map_comp _ _ _).trans (by rw [← Functor.comp_map, hd]; simp [eqToHom_map])

end Powers

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {B : Prestack k}

/-- Endomorphisms of finite order that are identities on all strata are so. -/
theorem eq_one_of_strata {ι : Type u} [Finite ι] {Z : qcohHo.obj (op (spreadPrestack X B ι))}
    {x : End Z} {N : ℕ} (hN : N ≠ 0) (hx : x ^ N = 1) (h : ∀ (κ : Type u) [Finite κ] (φ : ι → κ),
      Function.Surjective φ → (sheafPullback
        (distinctSpreadInclusion X B κ ≫ spreadDiagonal X B φ)).map x = 𝟙 _) : x = 1 := by
  obtain ⟨_, hp, _, _, _, _, -, _, -⟩ := exists_triangulated_qcohHo (k := k)
  have hs : IsIso (∑ j ∈ Finset.range N, x ^ j) :=
    _root_.MainEquivalence.isIso_of_strata X _ fun κ _ φ hφ => by
      set F := sheafPullback (distinctSpreadInclusion X B κ ≫ spreadDiagonal X B φ)
      have e : ∀ j, F.map (x ^ j) = 𝟙 _ := fun j =>
        (map_pow (F.mapEnd Z) x j).trans
          ((congrArg (fun y : End (F.obj Z) => y ^ j) (h κ φ hφ)).trans (one_pow j))
      rw [Functor.map_sum, Finset.sum_congr rfl fun j _ => e j, Finset.sum_const, Finset.card_range]
      exact @isIso_nsmul_id k _ _ _ (hp (distinctSpread X B κ)) N hN _
  refine sub_eq_zero.1 ((cancel_epi (∑ j ∈ Finset.range N, x ^ j)).1 ?_)
  exact (mul_geom_sum x N).trans ((sub_eq_zero.2 hx).trans Limits.comp_zero.symm)

/-- The same in the monoidal homotopy categories. -/
theorem eq_one_of_colourStrata {ι : Type u} [Finite ι] {Z : sheafColours (spreadPrestack X B ι)}
    {x : End Z} {N : ℕ} (hN : N ≠ 0) (hx : x ^ N = 1) (h : ∀ (κ : Type u) [Finite κ] (φ : ι → κ),
      Function.Surjective φ → (colourPullback
        (distinctSpreadInclusion X B κ ≫ spreadDiagonal X B φ)).map x = 𝟙 _) : x = 1 := by
  have hE (Y : Prestack k) : (toSheafColours Y).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor Y)
  have := hE (spreadPrestack X B ι)
  set E := toSheafColours (spreadPrestack X B ι)
  let i := E.objObjPreimageIso Z
  obtain ⟨y, hy⟩ : ∃ y : End (E.objPreimage Z), E.map y = i.symm.conj x := E.map_surjective _
  have hy' : y = 1 := eq_one_of_strata (N := N) hN (E.map_injective
    ((map_pow (E.mapEnd _) y N).trans ?_)) fun κ _ φ hφ => ?_
  · refine i.symm.conj.injective ?_
    rw [← hy, hy', map_one]
    exact E.map_id _
  · rw [Functor.mapEnd_apply, hy, ← Iso.conj_pow, hx, map_one]
    exact (E.map_id _).symm
  · have := hE (distinctSpread X B κ)
    refine (toSheafColours (distinctSpread X B κ)).map_injective ?_
    have e := Functor.congr_hom (sheafPullback_comp_toSheafColours
      (distinctSpreadInclusion X B κ ≫ spreadDiagonal X B φ)) y
    simp only [Functor.comp_map] at e
    rw [e, hy]
    simp [Iso.conj_apply, h κ φ hφ]

/-- **Moves that are trivial on all strata** are trivial on the diagonals. -/
theorem exists_map_move_spreadDiagonal {n : ℕ}
    (M : ActedSheaf (s := fun σ : Equiv.Perm (ULift.{u} (Fin (n + 1))) => spreadDiagonal X B σ)
      fun σ τ => (spreadDiagonal_comp X B τ σ).symm)
    {σ : Equiv.Perm (ULift.{u} (Fin (n + 1)))}
    (h : ∀ {r : ℕ} (q : ULift.{u} (Fin (n + 1)) → ULift.{u} (Fin (r + 1))),
      (∀ i, q (σ i) = q i) → ∃ h, (colourPullback (distinctSpreadInclusion X B _ ≫
        spreadDiagonal X B q)).map (M.move σ).hom = eqToHom h)
    {r : ℕ} (q : ULift.{u} (Fin (n + 1)) → ULift.{u} (Fin (r + 1))) (hq : ∀ i, q (σ i) = q i) :
    ∃ h, (colourPullback (spreadDiagonal X B q)).map (M.move σ).hom = eqToHom h := by
  refine ActedObject.exists_map_move_eq_of_detects M (isOfFinOrder_of_finite σ)
    (colourPullback_of_comp ((spreadDiagonal_comp X B σ q).symm.trans
      (congrArg (spreadDiagonal X B) (funext hq))))
    (I := {p : Σ κ : Type u, ULift.{u} (Fin (r + 1)) → κ // Finite p.1 ∧ Function.Surjective p.2})
    (fun p => colourPullback (distinctSpreadInclusion X B p.1.1 ≫ spreadDiagonal X B p.1.2))
    (fun hN hx h => eq_one_of_colourStrata hN hx fun κ hκ φ hφ => h ⟨⟨κ, φ⟩, hκ, hφ⟩) ?_
  rintro ⟨⟨κ, φ⟩, hκ, hφ⟩
  obtain ⟨m, ⟨e⟩⟩ := @Finite.exists_equiv_fin κ hκ
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := Nat.exists_eq_succ_of_ne_zero (by
    rintro rfl; exact (e (φ ⟨0⟩)).elim0)
  let e' : κ ≃ ULift.{u} (Fin (m + 1)) := e.trans Equiv.ulift.symm
  have hj : _root_.MainEquivalence.distinctSpreadForget X B e'.symm.injective ≫
      distinctSpreadInclusion X B _ ≫ spreadDiagonal X B (e' ∘ φ ∘ q) =
        (distinctSpreadInclusion X B κ ≫ spreadDiagonal X B φ) ≫ spreadDiagonal X B q := by
    rw [← Category.assoc, _root_.MainEquivalence.distinctSpreadForget_inclusion, Category.assoc,
      Category.assoc, ← spreadDiagonal_comp, ← spreadDiagonal_comp, ← Function.comp_assoc,
      Equiv.symm_comp_self, Function.id_comp]
  exact exists_map_eq_eqToHom_of_comp
    ((colourPullback_of_comp hj).trans (colourPullback_of_comp rfl).symm)
    (h (e' ∘ φ ∘ q) fun i => by simp [hq i])

end SatakeTheory.MainEquivalence
