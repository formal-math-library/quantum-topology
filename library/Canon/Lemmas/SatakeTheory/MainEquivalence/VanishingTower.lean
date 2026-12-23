import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.BoundedFamilies

/-!
# Maps into objects with a vanishing tower

Let an object `F` of a triangulated category be the bottom of a tower whose members, far up, receive
no maps from given suspensions of generators.  Then all maps to `F` that lift through the tower are
zero.  This happens if the maps from `T` to each object `G` lift along a map to `G` from an object
that a family of exact functors builds from `G`, desuspended at least once: then `T` has no maps to
those `F` whose values are uniformly bounded.  If `T` runs through the objects that an exact functor
with a fully faithful left adjoint kills, the functor is bijective on the maps to `F`.

## Main results

* `SatakeTheory.MainEquivalence.eq_zero_of_tower`: maps that lift through a tower.
* `SatakeTheory.MainEquivalence.eq_zero_of_isIso`: maps to objects with uniformly bounded values.
* `SatakeTheory.MainEquivalence.bijective_map_of_eq_zero`: functors with fully faithful left adjoints.
-/

universe v u

noncomputable section

namespace SatakeTheory.MainEquivalence

open CategoryTheory Limits Pretriangulated CoarseFunctor

variable {C : Type u} [Category.{v} C]

/-- Let `V` have a left inverse `W` up to a retract, and let a transformation to `V` be invertible
at `T`.  Then every map from `T` to `G` lifts along one map to `G`. -/
theorem exists_lift_of_isIso {D : Type*} [Category* D] {V E : C ⥤ D} {W : D ⥤ C} (β : E ⟶ V)
    {i : 𝟭 C ⟶ V ⋙ W} {r : V ⋙ W ⟶ 𝟭 C} (h : i ≫ r = 𝟙 _) {T G : C} [IsIso (β.app T)]
    (f : T ⟶ G) : ∃ f' : T ⟶ W.obj (E.obj G), f' ≫ W.map (β.app G) ≫ r.app G = f := by
  refine ⟨i.app T ≫ W.map (inv (β.app T) ≫ E.map f), ?_⟩
  have h1 : (inv (β.app T) ≫ E.map f) ≫ β.app G = V.map f := by simp
  have h2 : i.app T ≫ r.app T = 𝟙 T := congrArg (fun a => a.app T) h
  have h3 : W.map (V.map f) ≫ r.app G = r.app T ≫ f := r.naturality f
  rw [Category.assoc, ← W.map_comp_assoc, h1, h3, reassoc_of% h2]

variable [Preadditive C]

section Tower

variable {F : ℕ → C} (t : ∀ n, F (n + 1) ⟶ F n)

/-- If `A` has only zero maps to the members of a tower from some place on, then each family of maps
is the difference of one family of maps and its image under the tower. -/
theorem exists_sub_comp_eq {A : C} {N : ℕ} (hN : ∀ n, N ≤ n → ∀ f : A ⟶ F n, f = 0)
    (y : ∀ n, A ⟶ F n) : ∃ x : ∀ n, A ⟶ F n, ∀ n, x n - x (n + 1) ≫ t n = y n := by
  induction N generalizing F with
  | zero => exact ⟨fun _ => 0, fun n => (hN n n.zero_le _).trans (hN n n.zero_le _).symm⟩
  | succ N ih =>
    obtain ⟨x, hx⟩ := ih (F := fun n => F (n + 1)) (fun n => t (n + 1))
      (fun n hn => hN (n + 1) (by lia)) fun n => y (n + 1)
    exact ⟨fun | 0 => y 0 + x 0 ≫ t 0 | n + 1 => x n,
      fun | 0 => add_sub_cancel_right _ _ | n + 1 => hx n⟩

/-- The only family of maps which the tower keeps is zero. -/
theorem eq_zero_of_comp_eq {A : C} {N : ℕ} (hN : ∀ n, N ≤ n → ∀ f : A ⟶ F n, f = 0)
    {x : ∀ n, A ⟶ F n} (hx : ∀ n, x (n + 1) ≫ t n = x n) (n : ℕ) : x n = 0 := by
  induction N generalizing F n with
  | zero => exact hN n n.zero_le _
  | succ N ih =>
    have h := ih (F := fun n => F (n + 1)) (fun n => t (n + 1))
      (fun n hn => hN (n + 1) (by lia)) (x := fun n => x (n + 1)) fun n => hx (n + 1)
    cases n with
    | zero => rw [← hx, h, zero_comp]
    | succ n => exact h n

end Tower

variable [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A map that lifts through a tower is zero, if each object of a detecting family has only zero
maps to the members far up the tower. -/
theorem eq_zero_of_tower [HasProductsOfShape ℕ C] {ι : Type*} {A : ι → C}
    (hA : ∀ X : C, (∀ i (n : ℤ) (f : (A i)⟦n⟧ ⟶ X), f = 0) → IsZero X) {F : ℕ → C}
    (t : ∀ n, F (n + 1) ⟶ F n)
    (hF : ∀ i (m : ℤ), ∃ N, ∀ n, N ≤ n → ∀ f : (A i)⟦m⟧ ⟶ F n, f = 0) {T : C}
    (hT : ∀ n (f : T ⟶ F n), ∃ g : T ⟶ F (n + 1), g ≫ t n = f) (f : T ⟶ F 0) : f = 0 := by
  let s : ∏ᶜ F ⟶ ∏ᶜ F := Pi.lift fun n => Pi.π F n - Pi.π F (n + 1) ≫ t n
  have hs {X : C} (x : X ⟶ ∏ᶜ F) (n : ℕ) :
      (x ≫ s) ≫ Pi.π F n = x ≫ Pi.π F n - (x ≫ Pi.π F (n + 1)) ≫ t n := by
    simp [s, Preadditive.comp_sub]
  have h0 (i : ι) (m : ℤ) {x : (A i)⟦m⟧ ⟶ ∏ᶜ F} (hx : x ≫ s = 0) : x = 0 := by
    obtain ⟨N, hN⟩ := hF i m
    refine Pi.hom_ext _ _ fun n => ?_
    rw [zero_comp]
    refine eq_zero_of_comp_eq t hN (x := fun n => x ≫ Pi.π F n) (fun n => ?_) n
    have h := hs x n
    rw [hx, zero_comp] at h
    exact (sub_eq_zero.1 h.symm).symm
  obtain ⟨X, g, δ, hX⟩ := distinguished_cocone_triangle s
  have hg : s ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hX
  have hδ : δ ≫ s⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ hX
  have h1 : IsZero X := hA X fun i m a => by
    have h2 : a ≫ δ = 0 := by
      obtain ⟨x, hx⟩ := (shiftFunctor C (1 : ℤ)).map_surjective
        ((shiftFunctorAdd' C (m - 1) 1 m (by lia)).inv.app (A i) ≫ a ≫ δ)
      rw [h0 i (m - 1) (x := x) ((shiftFunctor C (1 : ℤ)).map_injective ?_), Functor.map_zero] at hx
      · exact (cancel_epi ((shiftFunctorAdd' C (m - 1) 1 m (by lia)).inv.app (A i))).1
          (hx.symm.trans comp_zero.symm)
      · rw [Functor.map_comp, hx, Functor.map_zero, Category.assoc, Category.assoc, hδ, comp_zero,
          comp_zero]
    obtain ⟨b, rfl⟩ : ∃ b : (A i)⟦m⟧ ⟶ ∏ᶜ F, a = b ≫ g := Triangle.coyoneda_exact₃ _ hX a h2
    obtain ⟨N, hN⟩ := hF i m
    obtain ⟨x, hx⟩ := exists_sub_comp_eq t hN fun n => b ≫ Pi.π F n
    have h3 : Pi.lift x ≫ s = b := Pi.hom_ext _ _ fun n => by
      rw [hs, Pi.lift_π, Pi.lift_π, hx]
    rw [← h3, Category.assoc, hg, comp_zero]
  have h2 : IsIso s := (Triangle.isZero₃_iff_isIso₁ _ hX).1 h1
  let φ (n : ℕ) : T ⟶ F n := Nat.rec f (fun n g => (hT n g).choose) n
  have hφ (n : ℕ) : φ (n + 1) ≫ t n = φ n := (hT n (φ n)).choose_spec
  have h3 : Pi.lift φ = 0 := (cancel_mono s).1 (Pi.hom_ext _ _ fun n => by
    rw [hs, Pi.lift_π, Pi.lift_π, hφ, sub_self, zero_comp, zero_comp])
  exact (Pi.lift_π φ 0).symm.trans (by rw [h3, zero_comp])

/-- An exact functor `c` with a fully faithful left adjoint is bijective on maps to an object
without maps from the objects that `c` kills. -/
theorem bijective_map_of_eq_zero {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D]
    [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {c : C ⥤ D}
    [c.CommShift ℤ] [c.IsTriangulated] {e : D ⥤ C} (adj : e ⊣ c) [IsIso adj.unit] {F : C}
    (hF : ∀ T : C, IsZero (c.obj T) → ∀ f : T ⟶ F, f = 0) (G : C) :
    Function.Bijective fun f : G ⟶ F => c.map f := by
  obtain ⟨T, g, δ, hT⟩ := distinguished_cocone_triangle (adj.counit.app G)
  have h1 : IsIso (c.map (adj.counit.app G)) := by
    have h : c.map (adj.counit.app G) = inv (adj.unit.app (c.obj G)) :=
      IsIso.eq_inv_of_hom_inv_id (adj.right_triangle_components G)
    exact h ▸ inferInstance
  have h2 : IsZero (c.obj T) :=
    (Triangle.isZero₃_iff_isIso₁ _ (c.map_distinguished _ hT)).2 h1
  have h3 (f : G ⟶ F) : adj.homEquiv _ _ (adj.counit.app G ≫ f) = c.map f := by
    rw [adj.homEquiv_unit, c.map_comp, adj.right_triangle_components_assoc]
  constructor
  · intro f f' h
    have h4 : adj.counit.app G ≫ (f - f') = 0 := by
      rw [Preadditive.comp_sub, sub_eq_zero]
      exact (adj.homEquiv _ _).injective ((h3 f).trans (h.trans (h3 f').symm))
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₂ _ hT (f - f') h4
    exact sub_eq_zero.1 (hk.trans ((congrArg _ (hF T h2 k)).trans comp_zero))
  · intro k
    obtain ⟨f, hf⟩ := Triangle.yoneda_exact₂ _ (inv_rot_of_distTriang _ hT)
      ((adj.homEquiv _ _).symm k) (hF _ (((shiftFunctor D (-1 : ℤ)).map_isZero h2).of_iso
        ((c.commShiftIso (-1 : ℤ)).app T)) _)
    exact ⟨f, (h3 f).symm.trans ((congrArg _ hf.symm).trans
      ((adj.homEquiv _ _).apply_symm_apply k))⟩

variable {J : Type*} {V : J → C ⥤ C}

/-- The objects that finitely many extensions build from the values of the functors `V j` at `F`,
desuspended at least `m` times. -/
def builtFrom (V : J → C ⥤ C) (F : C) (m : ℤ) : ObjectProperty C := fun Q =>
  ∀ P : ObjectProperty C, P.IsClosedUnderIsomorphisms → P.IsTriangulatedClosed₂ →
    (∀ j (n : ℤ), n + m ≤ 0 → P (((V j).obj F)⟦n⟧)) → P Q

variable [∀ j, (V j).CommShift ℤ] [∀ j, (V j).IsTriangulated]
  (hV : ∀ i j G, ∃ l, Nonempty ((V i).obj ((V j).obj G) ≅ (V l).obj G))
include hV

/-- What is built from objects built from `F` is built from `F`. -/
theorem builtFrom.trans {F G Q : C} {m n : ℤ} (hG : builtFrom V F m G) (hQ : builtFrom V G n Q) :
    builtFrom V F (m + n) Q := by
  intro P hP hP' h
  refine hQ P hP hP' fun j k hk => ?_
  refine hG (fun X => P (((V j).obj X)⟦k⟧)) ⟨fun e hX => ?_⟩ ⟨fun T hT h1 h3 => ?_⟩ fun i l hl => ?_
  · exact P.prop_of_iso ((shiftFunctor C k).mapIso ((V j).mapIso e)) hX
  · refine ObjectProperty.le_isoClosure _ _ ?_
    exact P.ext_of_isTriangulatedClosed₂ _
      (Triangle.shift_distinguished _ ((V j).map_distinguished _ hT) k) h1 h3
  · obtain ⟨a, ⟨e⟩⟩ := hV j i F
    refine P.prop_of_iso ?_ (h a (l + k) (by lia))
    exact (shiftFunctorAdd C l k).app _ ≪≫ (shiftFunctor C k).mapIso
      ((shiftFunctor C l).mapIso e.symm ≪≫ (((V j).commShiftIso l).app _).symm)

/-- Let all maps from `T` to each `G` lift along one map `Q ⟶ G`, with `Q` built from the `(V j) G`,
desuspended at least once.  If the maps from a detecting family to the `(V j) F` have one bound for
all `j`, then `T` has no maps to `F`. -/
theorem eq_zero_of_lifts [HasProductsOfShape ℕ C] {ι : Type*} {A : ι → C}
    (hA : ∀ X : C, (∀ i (n : ℤ) (f : (A i)⟦n⟧ ⟶ X), f = 0) → IsZero X) {T F : C}
    (hF : ∀ i, HasBoundedMaps V (A i) F)
    (hT : ∀ G : C, ∃ (Q : C) (g : Q ⟶ G), builtFrom V G 1 Q ∧ ∀ f : T ⟶ G, ∃ f', f' ≫ g = f)
    (f : T ⟶ F) : f = 0 := by
  choose Q g hb hg using hT
  let E (n : ℕ) : C := Nat.rec F (fun _ G => Q G) n
  have hE (n : ℕ) : builtFrom V F (n + 1) (E (n + 1)) := by
    induction n with
    | zero => exact hb F
    | succ n ih => exact ih.trans hV (hb _)
  refine eq_zero_of_tower hA (F := E) (fun n => g (E n)) (fun i m => ?_) (fun n => hg (E n)) f
  obtain ⟨b, hb⟩ := hF i
  refine ⟨(b - m).toNat + 1, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_left 1 _).trans hn)
  refine hE n (fun X => ∀ f : (A i)⟦m⟧ ⟶ X, f = 0) ⟨fun e hX f => ?_⟩ ⟨fun T hT h1 h3 => ?_⟩
    fun j k hk f => ?_
  · exact (cancel_mono e.inv).1 ((hX _).trans zero_comp.symm)
  · refine ObjectProperty.le_isoClosure _ _ fun f => ?_
    obtain ⟨x, rfl⟩ := Triangle.coyoneda_exact₂ _ hT f (h3 _)
    rw [h1 x, zero_comp]
  · obtain ⟨x, hx⟩ := (shiftFunctor C k).map_surjective
      ((shiftFunctorAdd' C (m - k) k m (by lia)).inv.app (A i) ≫ f)
    rw [hb (m - k) (by lia) j x, Functor.map_zero] at hx
    exact (cancel_epi _).1 (hx.symm.trans comp_zero.symm)

/-- **One relation is enough.**  Let `V'` have a left inverse `W` up to a retract, and let a
transformation `E ⟶ V'` be invertible at `T`.  If `W (E G)` is built from the values of the
representations at `G`, desuspended at least once, then `T` has no maps to the objects with
uniformly bounded values. -/
theorem eq_zero_of_isIso [HasProductsOfShape ℕ C] {ι : Type*} {A : ι → C}
    (hA : ∀ X : C, (∀ i (n : ℤ) (f : (A i)⟦n⟧ ⟶ X), f = 0) → IsZero X) {T F : C}
    (hF : ∀ i, HasBoundedMaps V (A i) F) {D : Type*} [Category* D] {V' E : C ⥤ D} {W : D ⥤ C}
    (hE : ∀ G, builtFrom V G 1 (W.obj (E.obj G))) (β : E ⟶ V') [IsIso (β.app T)]
    {i : 𝟭 C ⟶ V' ⋙ W} {r : V' ⋙ W ⟶ 𝟭 C} (h : i ≫ r = 𝟙 _) (f : T ⟶ F) : f = 0 :=
  eq_zero_of_lifts hV hA hF (fun G => ⟨_, _, hE G, exists_lift_of_isIso β h⟩) f

end SatakeTheory.MainEquivalence
