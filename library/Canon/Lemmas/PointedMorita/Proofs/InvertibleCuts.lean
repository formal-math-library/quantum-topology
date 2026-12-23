import Canon.Lemmas.PointedMorita.Combs
import Canon.Lemmas.PointedMorita.Proofs.InvisibleHyperplanes

/-!
# Invertible hyperplanes

Constructible factorization algebras on `ℝⁿ` with hyperplanes perpendicular to one axis are like
chains of bimodules, and push-forwards that join two hyperplanes compose the bimodules.  A bimodule
with an inverse is a hyperplane that the algebra does not see: if, of three hyperplanes, only the
last can be seen after the first two are joined, and only the first after the last two are joined,
then the first cannot be seen at all.

The reason is the property "two out of six" of equivalences.  Let `L₀ ⊂ L₁ ⊂ L₂ ⊂ L₃` be boxes such
that `Lᵢ` meets the first `i` of the hyperplanes.  The values on `L₀` and `L₂` agree, and so do
those on `L₁` and `L₃`; so those on `L₀` and `L₁` agree.

## Main results

* `FactorizationHomology.Stratification.isConstructible_of_collapses`: the statement for algebras.
* `FactorizationHomology.exists_map_eq_of_collapses`: the statement for chains of them.
* `FactorizationHomology.exists_combMaps`: the collapse maps exist.
-/

universe u

open CategoryTheory SSet Simplicial Opposite HigherCat InfinityCat TopologicalSpace Set

noncomputable section

namespace FactorizationHomology.Stratification

variable {n m : ℕ} {X Y Z X₀ X₁ X₁' X₂ X₂' X₃ : Stratification n m} {r : SegalGamma}
  {𝒯 : Set (Set (Fin n))} {C : SymmetricMonoidalInfinityCategory.{u}}
  {A B B' : nerve (OpenFam (Copies.{u} n r)) ⟶ C.total} {s : Set (Fin r)} {d : Fin n} {p : ℝ}

/-- Boxes that differ in the direction `d` only meet the same flats if they meet the only hyperplane
perpendicular to the axis `d` at the same time. -/
theorem meetSameFlats_withSide (hd : range (X.cut d) ⊆ {p}) (c : RnBox n) {x y x' y' : ℝ}
    (h : x < y) (h' : x' < y') (hp : p ∈ Ioo x y ↔ p ∈ Ioo x' y') :
    X.MeetSameFlats 𝒯 (c.withSide d h).openSet.{u} (c.withSide d h').openSet :=
  meetSameFlats_openSet_iff.2 fun T _ z hz => forall₂_congr fun e he => by
    rcases eq_or_ne e d with rfl | hne
    · rw [(withSide_self h).1, (withSide_self h).2, (withSide_self h').1, (withSide_self h').2,
        show z e = p from hd (hz e he)]
      exact hp
    · rw [(withSide_of_ne h e hne).1, (withSide_of_ne h e hne).2, (withSide_of_ne h' e hne).1,
        (withSide_of_ne h' e hne).2]

/-- The preimage of a box under a collapse map in the direction `d`. -/
theorem comap_withSide {f : X ⟶ Y} {φ : ℝ → ℝ} (hf : ∀ e ≠ d, f.collapse e = OrderHom.id)
    (hφ : ∀ z : ℝ, f.collapse d z = φ z) (c : RnBox n) {x y a b : ℝ} (h : x < y) (h' : a < b)
    (hab : ∀ z, z ∈ Ioo x y ↔ φ z ∈ Ioo a b) :
    comap f (c.withSide d h').openSet.{u} = (c.withSide d h).openSet :=
  comap_openSet f fun e z => by
    rcases eq_or_ne e d with rfl | hne
    · rw [(withSide_self h).1, (withSide_self h).2, (withSide_self h').1, (withSide_self h').2, hφ,
        hab]
      simp
    · rw [(withSide_of_ne h e hne).1, (withSide_of_ne h e hne).2, (withSide_of_ne h' e hne).1,
        (withSide_of_ne h' e hne).2, hf e hne]
      simp

/-- Let the push-forward of `A` along `f` invert the same inclusions as an algebra `B` that sees one
hyperplane only in the direction `d`.  Then `A` inverts the inclusion of the preimages of two boxes
that differ in this direction only and meet the hyperplane at the same time. -/
theorem inverts_withSide {f : X ⟶ Y} {φ : ℝ → ℝ} (hf : ∀ e ≠ d, f.collapse e = OrderHom.id)
    (hφ : ∀ z : ℝ, f.collapse d z = φ z) (hB : Z.IsConstructible 𝒯 C B)
    (hd : range (Z.cut d) ⊆ {p}) (hAB : ∀ a b, Inverts B s a b → Inverts (C := C)
      ((opens n m).map (Quiver.Hom.op ((𝟙 r, f) : (r, X) ⟶ (r, Y))) ≫ A) s a b) (c : RnBox n)
    {x y x' y' a b a' b' : ℝ} (h : x < y) (h' : x' < y') (hx : x' ≤ x) (hy : y ≤ y')
    (hab : ∀ z, z ∈ Ioo x y ↔ φ z ∈ Ioo a b) (hab' : ∀ z, z ∈ Ioo x' y' ↔ φ z ∈ Ioo a' b')
    (hp : p ∈ Ioo a b ↔ p ∈ Ioo a' b') : Inverts A s (c.withSide d h) (c.withSide d h') := by
  have lt {x y a b : ℝ} (h : x < y) (hab : ∀ z, z ∈ Ioo x y ↔ φ z ∈ Ioo a b) : a < b := by
    obtain ⟨z, hz⟩ := exists_between h
    exact ((hab z).1 hz).1.trans ((hab z).1 hz).2
  obtain ⟨ha, hb⟩ := (Ioo_subset_Ioo_iff (lt h hab)).1 fun t ht => by
    obtain ⟨w, hw⟩ := f.surjective d t
    obtain ⟨z, rfl⟩ := exists_real (f.surjective d) hw
    obtain rfl : φ z = t := EReal.coe_injective ((hφ z).symm.trans hw)
    exact (hab' z).1 (Ioo_subset_Ioo hx hy ((hab z).2 ht))
  exact (inverts_comp_iff f (comap_withSide hf hφ c h (lt h hab) hab)
    (comap_withSide hf hφ c h' (lt h' hab') hab') (withSide_le_withSide _ _ le_rfl ha hb)
      (withSide_le_withSide h h' le_rfl hx hy)).1
        (hAB _ _ ((isConstructible_iff.1 hB).2 s _ _ (meetSameFlats_withSide hd c _ _ hp)))

/-- Preimages of intervals under the map that joins `0` and `1`. -/
theorem mem_Ioo_max_iff {x y a b : ℝ} (ha : x < 0 ∧ a = x + 1 ∨ 1 ≤ x ∧ a = x)
    (hb : y ≤ 0 ∧ b = y + 1 ∨ 1 < y ∧ b = y) (z : ℝ) :
    z ∈ Ioo x y ↔ max z (min (z + 1) 1) ∈ Ioo a b := by
  simp only [mem_Ioo, lt_max_iff, max_lt_iff, lt_min_iff, min_lt_iff]
  grind

/-- Preimages of intervals under the map that joins `1` and `2`. -/
theorem mem_Ioo_min_iff {x y a b : ℝ} (ha : x < 1 ∧ a = x ∨ 2 ≤ x ∧ a = x - 1)
    (hb : y ≤ 1 ∧ b = y ∨ 2 < y ∧ b = y - 1) (z : ℝ) :
    z ∈ Ioo x y ↔ min z (max (z - 1) 1) ∈ Ioo a b := by
  simp only [mem_Ioo, lt_max_iff, max_lt_iff, lt_min_iff, min_lt_iff]
  grind

/-- **Invertible hyperplanes are invisible.**  Let `f₁` join the hyperplanes at `0` and `1`, and let
`f₂` join those at `1` and `2`.  Let the push-forward of `A` along `f₁` see only the hyperplane at
`2`, like `B'`, and the push-forward along `f₂` only that at `0`, like `B`.  Then `B` is
constructible without this hyperplane. -/
theorem isConstructible_of_collapses {f₁ : X₃ ⟶ X₂'} {f₂ : X₃ ⟶ X₂}
    (hf₁ : ∀ e ≠ d, f₁.collapse e = OrderHom.id) (hf₂ : ∀ e ≠ d, f₂.collapse e = OrderHom.id)
    (hφ₁ : ∀ z : ℝ, f₁.collapse d z = (max z (min (z + 1) 1) : ℝ))
    (hφ₂ : ∀ z : ℝ, f₂.collapse d z = (min z (max (z - 1) 1) : ℝ))
    (hB : X₁.IsConstructible 𝒯 C B) (hB' : X₁'.IsConstructible 𝒯 C B')
    (hd : range (X₁.cut d) ⊆ {0}) (hd' : range (X₁'.cut d) ⊆ {2})
    (h₀ : ∀ e ≠ d, range (X₁.cut e) ⊆ range (X₀.cut e))
    (h₁ : ∀ s a b, Inverts B' s a b → Inverts (C := C)
      ((opens n m).map (Quiver.Hom.op ((𝟙 r, f₁) : (r, X₃) ⟶ (r, X₂'))) ≫ A) s a b)
    (h₂ : ∀ s a b, Inverts B s a b ↔ Inverts (C := C)
      ((opens n m).map (Quiver.Hom.op ((𝟙 r, f₂) : (r, X₃) ⟶ (r, X₂))) ≫ A) s a b) :
    X₀.IsConstructible 𝒯 C B := by
  have key (s : Set (Fin r)) (c : RnBox n) {u v : ℝ} (hu : u < 0) (hv : 0 < v) (hv' : v ≤ 1) :
      Inverts A s (c.withSide d hu) (c.withSide d (hu.trans hv)) ∧
        Inverts A s (c.withSide d hv) (c.withSide d (hu.trans hv)) := by
    have e₁ {x y x' y' a b a' b' : ℝ} (h : x < y) (h' : x' < y') :=
      inverts_withSide (A := A) (a := a) (b := b) (a' := a') (b' := b') hf₁ hφ₁ hB' hd'
        (h₁ s) c h h'
    have e₂ {x y x' y' a b a' b' : ℝ} (h : x < y) (h' : x' < y') :=
      inverts_withSide (A := A) (a := a) (b := b) (a' := a') (b' := b') hf₂ hφ₂ hB hd
        (fun a b => (h₂ s a b).1) c h h'
    have le {x y x' y' : ℝ} (h : x < y) (h' : x' < y') (hx : x' ≤ x) (hy : y ≤ y') :
      c.withSide d h ≤ c.withSide d h' := withSide_le_withSide h h' le_rfl hx hy
    have h₂₃ : (2 : ℝ) < 3 := by norm_num
    have h₁₃ : (1 : ℝ) < 3 := by norm_num
    have hu₃ : u < 3 := hu.trans zero_lt_three
    have hu₂ : u < 3 / 2 := hu.trans (by norm_num)
    have l₁ : Inverts A s (c.withSide d hu) (c.withSide d hu₂) :=
      e₁ _ _ le_rfl (by norm_num) (mem_Ioo_max_iff (.inl ⟨hu, rfl⟩) (.inl ⟨le_rfl, rfl⟩))
        (mem_Ioo_max_iff (.inl ⟨hu, rfl⟩) (.inr ⟨by norm_num, rfl⟩))
        (iff_of_false (fun h => absurd h.2 (by norm_num)) fun h => absurd h.2 (by norm_num))
    have l₂ : Inverts A s (c.withSide d (hu.trans hv)) (c.withSide d hu₃) :=
      e₂ _ _ le_rfl (by linarith) (mem_Ioo_min_iff (.inl ⟨hu.trans one_pos, rfl⟩) (.inl ⟨hv', rfl⟩))
        (mem_Ioo_min_iff (.inl ⟨hu.trans one_pos, rfl⟩) (.inr ⟨h₂₃, rfl⟩))
        (iff_of_true ⟨hu, hv⟩ ⟨hu, by norm_num⟩)
    have l₃ : Inverts A s (c.withSide d h₂₃) (c.withSide d zero_lt_three) :=
      e₂ _ _ zero_le_two le_rfl (mem_Ioo_min_iff (.inr ⟨le_rfl, rfl⟩) (.inr ⟨h₂₃, rfl⟩))
        (mem_Ioo_min_iff (.inl ⟨one_pos, rfl⟩) (.inr ⟨h₂₃, rfl⟩))
        (iff_of_false (fun h => absurd h.1 (by norm_num)) fun h => h.1.false)
    have l₄ : Inverts A s (c.withSide d h₁₃) (c.withSide d hu₃) :=
      e₁ _ _ (hu.trans one_pos).le le_rfl (mem_Ioo_max_iff (.inr ⟨le_rfl, rfl⟩) (.inr ⟨h₁₃, rfl⟩))
        (mem_Ioo_max_iff (.inl ⟨hu, rfl⟩) (.inr ⟨h₁₃, rfl⟩))
        (iff_of_true ⟨one_lt_two, h₂₃⟩ ⟨by linarith, h₂₃⟩)
    have l₅ : Inverts A s (c.withSide d hv) (c.withSide d zero_lt_three) :=
      e₂ _ _ le_rfl (by linarith) (mem_Ioo_min_iff (.inl ⟨one_pos, rfl⟩) (.inl ⟨hv', rfl⟩))
        (mem_Ioo_min_iff (.inl ⟨one_pos, rfl⟩) (.inr ⟨h₂₃, rfl⟩))
        (iff_of_false (fun h => h.1.false) fun h => h.1.false)
    refine ⟨l₁.of_two_of_six (le _ _ le_rfl hv.le) (le _ _ le_rfl (by linarith))
      (le _ _ le_rfl (by norm_num)) l₂, ?_⟩
    have l₆ := l₃.of_two_of_six (le _ _ one_le_two le_rfl) (le _ _ zero_le_one le_rfl)
      (le _ _ hu.le le_rfl) l₄
    have l₇ := (l₆.of_trans (le _ _ one_le_two le_rfl) l₃).of_trans (le _ _ zero_le_one le_rfl) l₄
    exact (l₅.trans (le _ _ le_rfl (by linarith)) (le _ _ hu.le le_rfl) l₇).of_two_of_six
      (le _ _ hu.le le_rfl) (le _ _ le_rfl (by linarith)) le_rfl l₂
  refine hB.of_halves hd h₀ fun s c x y hx hy => ?_
  have hv : 0 < min y 1 := lt_min hy one_pos
  have m {x y x' y' : ℝ} (h : x < y) (h' : x' < y') (hp : 0 ∈ Ioo x y ↔ 0 ∈ Ioo x' y') :
      Inverts B s (c.withSide d h) (c.withSide d h') :=
    (isConstructible_iff.1 hB).2 s _ _ (meetSameFlats_withSide hd c h h' hp)
  have t {x y x' y' : ℝ} (h : x < y) (h' : x' < y') (hx : x' ≤ x) (hy : y ≤ y') (hx₁ : x < 1)
      (hy₁ : y' ≤ 1) (k : Inverts A s (c.withSide d h) (c.withSide d h')) :
      Inverts B s (c.withSide d h) (c.withSide d h') := by
    have le := withSide_le_withSide (d := d) h h' (le_refl c) hx hy
    exact (h₂ s _ _).2 ((inverts_comp_iff f₂ (comap_withSide hf₂ hφ₂ c h h (mem_Ioo_min_iff
      (.inl ⟨hx₁, rfl⟩) (.inl ⟨hy.trans hy₁, rfl⟩))) (comap_withSide hf₂ hφ₂ c h' h'
        (mem_Ioo_min_iff (.inl ⟨hx.trans_lt hx₁, rfl⟩) (.inl ⟨hy₁, rfl⟩))) le le).2 k)
  have le {x y x' y' : ℝ} (h : x < y) (h' : x' < y') (hx : x' ≤ x) (hy : y ≤ y') :
    c.withSide d h ≤ c.withSide d h' := withSide_le_withSide h h' le_rfl hx hy
  obtain ⟨k₁, k₂⟩ := key s c hx hv (min_le_right _ _)
  have k₃ := m (hx.trans hv) (hx.trans hy) (iff_of_true ⟨hx, hv⟩ ⟨hx, hy⟩)
  have k₄ := le (hx.trans hv) (hx.trans hy) le_rfl (min_le_left _ _)
  refine ⟨(t _ _ le_rfl hv.le (hx.trans one_pos) (min_le_right _ _) k₁).trans
    (le _ _ le_rfl hv.le) k₄ k₃, ?_⟩
  exact (m hv hy (iff_of_false (fun h => h.1.false) fun h => h.1.false)).of_trans
    (le _ _ le_rfl (min_le_left _ _)) ((t _ _ hx.le le_rfl one_pos (min_le_right _ _) k₂).trans
      (le _ _ hx.le le_rfl) k₄ k₃)

/-- Two stratifications with the same hyperplanes, except that the first has none in the direction
`d`. -/
theorem isConstructible_notMem_iff (hd : ∀ z, z ∉ range (X.cut d))
    (h : ∀ e ≠ d, range (X.cut e) = range (Y.cut e)) :
    Y.IsConstructible {T | T ∈ 𝒯 ∧ d ∉ T} C A ↔ X.IsConstructible 𝒯 C A := by
  rw [isConstructible_iff, isConstructible_iff]
  refine and_congr_right fun _ => forall₃_congr fun s a b => imp_congr_left ?_
  rw [meetSameFlats_openSet_iff, meetSameFlats_openSet_iff]
  refine ⟨fun k T hT x hx => ?_, fun k T hT x hx => ?_⟩
  · have hdT : d ∉ T := fun h => hd _ (hx d h)
    exact k T ⟨hT, hdT⟩ x fun e he => h e (fun h => hdT (h ▸ he)) ▸ hx e he
  · exact k T hT.1 x fun e he => h e (fun h => hT.2 (h ▸ he)) ▸ hx e he

end FactorizationHomology.Stratification

namespace FactorizationHomology

open Stratification

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {𝒯 : Set (Set (Fin n))}
  {h : IsSymmetricMonoidal (π.app (op (zeroIndex m)))} {r : SegalGamma}

/-- If two chains have push-forwards in the same path component, one of them without moving the
points of space, their objects invert the same inclusions of boxes. -/
theorem inverts_chainObject_iff {X Y Z : Stratification n m} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hg : ∀ e, g.collapse e = OrderHom.id) {M : ((factorizationSpaces π 𝒯 h).obj (r, X)) _⦋0⦌}
    {N : ((factorizationSpaces π 𝒯 h).obj (r, Y)) _⦋0⦌}
    (e : π₀.mk (((factorizationSpaces π 𝒯 h).map ((𝟙 r, g) : (r, Y) ⟶ (r, Z))).app _ N) =
      π₀.mk (((factorizationSpaces π 𝒯 h).map ((𝟙 r, f) : (r, X) ⟶ (r, Z))).app _ M))
    (k : (stdSimplex.{u}.obj (Z.index (Fin.castAdd m (Fin.last n)))) _⦋0⦌)
    {A : nerve (OpenFam (Copies.{u} n r)) ⟶ 𝒱.obj (op (zeroIndex m))}
    {B : nerve (OpenFam (Copies.{u} n r)) ⟶ 𝒱.obj (op (zeroIndex m))}
    (hA : A ≫ 𝒱.map (toZero ((rowIndex n m).obj (r, X)).unop).op =
      chainObject M ((SSet.stdSimplex.map (f.index (Fin.castAdd m (Fin.last n)))).app _ k))
    (hB : B ≫ 𝒱.map (toZero ((rowIndex n m).obj (r, Y)).unop).op =
      chainObject N ((SSet.stdSimplex.map (g.index (Fin.castAdd m (Fin.last n)))).app _ k))
    (s : Set (Fin r)) (a b : RnBox n) : Inverts (C := ⟨_, _, h⟩) B s a b ↔ Inverts (C := ⟨_, _, h⟩)
      ((opens n m).map (Quiver.Hom.op ((𝟙 r, f) : (r, X) ⟶ (r, Z))) ≫ A) s a b := by
  obtain ⟨v, hv⟩ := exists_chainObject_map_comp (h := h) (𝒯 := 𝒯) (r, Z)
  have : Quasicategory (𝒱.obj (op (zeroIndex m))) := Operators.quasicategory_total ⟨_, _, h⟩
  have e₁ := hv ((𝟙 r, g) : (r, Y) ⟶ (r, Z)) N k B hB
  have e₂ := hv ((𝟙 r, f) : (r, X) ⟶ (r, Z)) M k A hA
  have key := isInvertibleEdge_chainObject_iff e k v
  rw [e₁, e₂] at key
  have e₃ := (congrArg (· ≫ B) (opens_map_eq_id.{u} r g hg)).trans (Category.id_comp B)
  exact forall_congr' fun hab => (iff_of_eq (congrArg (fun φ : _ ⟶ 𝒱.obj (op (zeroIndex m)) =>
    SSet.IsInvertibleEdge _ (φ.app (op ⦋1⦌) _)) e₃)).symm.trans (key _)

theorem surjective_stdSimplex_map_app {a b : SimplexCategory} (θ : a ⟶ b) [IsIso θ] :
    Function.Surjective ((SSet.stdSimplex.{u}.map θ).app (op ⦋0⦌)) :=
  fun k => ⟨(SSet.stdSimplex.map (inv θ)).app _ k, ConcreteCategory.congr_hom (NatTrans.congr_app
    ((SSet.stdSimplex.map_comp _ _).symm.trans ((congrArg _ (IsIso.inv_hom_id θ)).trans
      (SSet.stdSimplex.map_id _))) (op ⦋0⦌)) k⟩

/-- **Invertible hyperplanes are invisible, for chains.**  Let `M` be a chain over three hyperplanes
at `0`, `1`, `2`.  If only the last one can be seen after the first two are joined by `f₁`, and only
the first one after the last two are joined by `f₂`, then the first one cannot be seen at all. -/
theorem exists_map_eq_of_collapses {X₀ X₁ X₁' X₂ X₂' X₃ : Stratification n m} {d : Fin n}
    {f₁ : X₃ ⟶ X₂'} {f₂ : X₃ ⟶ X₂} {g₀ : X₀ ⟶ X₁} {g₁ : X₁' ⟶ X₂'} {g₂ : X₁ ⟶ X₂}
    (hf₁ : ∀ e ≠ d, f₁.collapse e = OrderHom.id) (hf₂ : ∀ e ≠ d, f₂.collapse e = OrderHom.id)
    (hφ₁ : ∀ z : ℝ, f₁.collapse d z = (max z (min (z + 1) 1) : ℝ))
    (hφ₂ : ∀ z : ℝ, f₂.collapse d z = (min z (max (z - 1) 1) : ℝ))
    (hg₀ : ∀ e, g₀.collapse e = OrderHom.id) (hg₁ : ∀ e, g₁.collapse e = OrderHom.id)
    (hg₂ : ∀ e, g₂.collapse e = OrderHom.id)
    (hi₀ : ∀ i : Fin (n + 1 + m), n ≤ i.1 → IsIso (g₀.index i))
    [IsIso (f₁.index (Fin.castAdd m (Fin.last n)))] [IsIso (g₂.index (Fin.castAdd m (Fin.last n)))]
    (hd₀ : ∀ z, z ∉ range (X₀.cut d)) (hd : range (X₁.cut d) ⊆ {0}) (hd' : range (X₁'.cut d) ⊆ {2})
    (h₀ : ∀ e ≠ d, range (X₀.cut e) = range (X₁.cut e))
    {M : ((factorizationSpaces π 𝒯 h).obj (r, X₃)) _⦋0⦌}
    {N' : ((factorizationSpaces π 𝒯 h).obj (r, X₁')) _⦋0⦌}
    {N : ((factorizationSpaces π 𝒯 h).obj (r, X₁)) _⦋0⦌}
    (e₁ : π₀.mk (((factorizationSpaces π 𝒯 h).map ((𝟙 r, g₁) : (r, X₁') ⟶ (r, X₂'))).app _ N') =
      π₀.mk (((factorizationSpaces π 𝒯 h).map ((𝟙 r, f₁) : (r, X₃) ⟶ (r, X₂'))).app _ M))
    (e₂ : π₀.mk (((factorizationSpaces π 𝒯 h).map ((𝟙 r, g₂) : (r, X₁) ⟶ (r, X₂))).app _ N) =
      π₀.mk (((factorizationSpaces π 𝒯 h).map ((𝟙 r, f₂) : (r, X₃) ⟶ (r, X₂))).app _ M)) :
    ∃ N₀ : ((factorizationSpaces π 𝒯 h).obj (r, X₀)) _⦋0⦌,
      ((factorizationSpaces π 𝒯 h).map ((𝟙 r, g₀) : (r, X₀) ⟶ (r, X₁))).app _ N₀ = N := by
  have hT (X : Stratification n m) (r : SegalGamma)
      (A : nerve (OpenFam (Copies.{u} n r)) ⟶ 𝒱.obj (op (zeroIndex m)))
      (hA : X.IsConstructible {T | T ∈ 𝒯 ∧ d ∉ T} ⟨_, _, h⟩ A) : X.IsConstructible 𝒯 ⟨_, _, h⟩ A :=
    ⟨hA.1, fun s U W hUW hU hW k => hA.2 s U W hUW hU hW fun T hT => k T hT.1⟩
  obtain ⟨σ, hσ⟩ := exists_comp_factorizationSpaces_map (π := π) (h := h) (r := r) hT hg₀
    (fun A => (isConstructible_notMem_iff hd₀ h₀).1) hi₀
  obtain ⟨N₁, rfl⟩ := (mem_range_factorizationSpacesMap_iff (π := π) hT N).2 fun k => by
    obtain ⟨k₂, rfl⟩ := surjective_stdSimplex_map_app (g₂.index (Fin.castAdd m (Fin.last n))) k
    obtain ⟨B, hB, hBk⟩ := chainObject_mem N _
    obtain ⟨A, -, hA⟩ := chainObject_mem M
      ((SSet.stdSimplex.map (f₂.index (Fin.castAdd m (Fin.last n)))).app _ k₂)
    obtain ⟨k₁, hk₁⟩ := surjective_stdSimplex_map_app (f₁.index (Fin.castAdd m (Fin.last n)))
      ((SSet.stdSimplex.map (f₂.index (Fin.castAdd m (Fin.last n)))).app _ k₂)
    obtain ⟨B', hB', hBk'⟩ := chainObject_mem N'
      ((SSet.stdSimplex.map (g₁.index (Fin.castAdd m (Fin.last n)))).app _ k₁)
    exact ⟨B, (isConstructible_notMem_iff hd₀ h₀).2 (isConstructible_of_collapses hf₁ hf₂ hφ₁ hφ₂ hB
      hB' hd hd' (fun e he => (h₀ e he).ge)
      (fun s a b => (inverts_chainObject_iff hg₁ e₁ k₁ (hk₁ ▸ hA) hBk' s a b).1)
      (inverts_chainObject_iff hg₂ e₂ k₂ hA hBk)), hBk⟩
  exact ⟨σ.app _ N₁, congrArg (fun φ : _ ⟶ (factorizationSpaces π 𝒯 h).obj _ => φ.app _ N₁) hσ⟩

/-- The collapse maps for which invertible hyperplanes are invisible exist over the faces and
degeneracies of a slice in a direction of space. -/
theorem exists_combMaps (d : Fin n) (K : Fin (n + 1 + m) → SimplexCategory) :
    ∃ (f₁ : comb d K ⦋3⦌ 0 ⟶ comb d K ⦋2⦌ 1) (f₂ : comb d K ⦋3⦌ 0 ⟶ comb d K ⦋2⦌ 0)
      (g₀ : comb d K ⦋0⦌ 0 ⟶ comb d K ⦋1⦌ 0) (g₁ : comb d K ⦋1⦌ 2 ⟶ comb d K ⦋2⦌ 1)
      (g₂ : comb d K ⦋1⦌ 0 ⟶ comb d K ⦋2⦌ 0),
      f₁.index = (sliceFunctor (place m d) K).map (SimplexCategory.δ 1) ∧
      f₂.index = (sliceFunctor (place m d) K).map (SimplexCategory.δ 2) ∧
      g₀.index = (sliceFunctor (place m d) K).map (SimplexCategory.σ 0) ∧
      g₁.index = (sliceFunctor (place m d) K).map (SimplexCategory.σ 0) ∧
      g₂.index = (sliceFunctor (place m d) K).map (SimplexCategory.σ 1) ∧
      (∀ e, g₀.collapse e = OrderHom.id) ∧
      ∀ (r : SegalGamma) (M : ((factorizationSpaces π 𝒯 h).obj (r, comb d K ⦋3⦌ 0)) _⦋0⦌)
        (N' : ((factorizationSpaces π 𝒯 h).obj (r, comb d K ⦋1⦌ 2)) _⦋0⦌)
        (N : ((factorizationSpaces π 𝒯 h).obj (r, comb d K ⦋1⦌ 0)) _⦋0⦌),
        π₀.mk (((factorizationSpaces π 𝒯 h).map
            ((𝟙 r, g₁) : (r, comb d K ⦋1⦌ 2) ⟶ (r, comb d K ⦋2⦌ 1))).app _ N') =
          π₀.mk (((factorizationSpaces π 𝒯 h).map
            ((𝟙 r, f₁) : (r, comb d K ⦋3⦌ 0) ⟶ (r, comb d K ⦋2⦌ 1))).app _ M) →
        π₀.mk (((factorizationSpaces π 𝒯 h).map
            ((𝟙 r, g₂) : (r, comb d K ⦋1⦌ 0) ⟶ (r, comb d K ⦋2⦌ 0))).app _ N) =
          π₀.mk (((factorizationSpaces π 𝒯 h).map
            ((𝟙 r, f₂) : (r, comb d K ⦋3⦌ 0) ⟶ (r, comb d K ⦋2⦌ 0))).app _ M) →
        ∃ N₀ : ((factorizationSpaces π 𝒯 h).obj (r, comb d K ⦋0⦌ 0)) _⦋0⦌,
          ((factorizationSpaces π 𝒯 h).map
            ((𝟙 r, g₀) : (r, comb d K ⦋0⦌ 0) ⟶ (r, comb d K ⦋1⦌ 0))).app _ N₀ = N := by
  obtain ⟨φ₁, hφ₁, h₁⟩ := exists_extendedLine_map (φ := fun z => max z (min (z + 1) 1))
    (fun x y hxy => max_le_max hxy (min_le_min_right _ (add_le_add_left hxy _))) fun y =>
      (le_total y 1).elim (fun hy => ⟨y - 1, by simp [hy]⟩) fun hy =>
        ⟨y, max_eq_left ((min_le_right _ _).trans hy)⟩
  obtain ⟨φ₂, hφ₂, h₂⟩ := exists_extendedLine_map (φ := fun z => min z (max (z - 1) 1))
    (fun x y hxy => min_le_min hxy (max_le_max_right _ (sub_le_sub_right hxy _))) fun y =>
      (le_total y 1).elim (fun hy => ⟨y, min_eq_left (hy.trans (le_max_right _ _))⟩) fun hy =>
        ⟨y + 1, by simp [hy]⟩
  obtain ⟨f₁, hf₁, hf₁', hf₁''⟩ := exists_comb_hom d K (SimplexCategory.δ (1 : Fin 4)) (s := 0)
    (t := 1) hφ₁ (![0, 0, 1] : Fin 3 → Fin 2) (by decide) (fun i => (h₁ _).trans (by
      fin_cases i <;> norm_num))
  obtain ⟨f₂, hf₂, hf₂', hf₂''⟩ := exists_comb_hom d K (SimplexCategory.δ (2 : Fin 4)) (s := 0)
    (t := 0) hφ₂ (![0, 1, 1] : Fin 3 → Fin 2) (by decide) (fun i => (h₂ _).trans (by
      fin_cases i <;> norm_num))
  obtain ⟨g₀, hg₀, hg₀', hg₀''⟩ := exists_comb_hom d K (SimplexCategory.σ (0 : Fin 1)) (s := 0)
    (t := 0) (φ := OrderHom.id) Function.surjective_id (Fin.elim0 : Fin 0 → Fin 1) (by decide)
      (fun i => i.elim0)
  obtain ⟨g₁, hg₁, hg₁', hg₁''⟩ := exists_comb_hom d K (SimplexCategory.σ (0 : Fin 2)) (s := 2)
    (t := 1) (φ := OrderHom.id) Function.surjective_id (fun _ => 1 : Fin 1 → Fin 2) (by decide)
      (fun i => by fin_cases i; norm_num)
  obtain ⟨g₂, hg₂, hg₂', hg₂''⟩ := exists_comb_hom d K (SimplexCategory.σ (1 : Fin 2)) (s := 0)
    (t := 0) (φ := OrderHom.id) Function.surjective_id (fun _ => 0 : Fin 1 → Fin 2) (by decide)
      (fun i => by fin_cases i; norm_num)
  have all {X Y : Stratification n m} {f : X ⟶ Y} (h : f.collapse d = OrderHom.id)
      (h' : ∀ e ≠ d, f.collapse e = OrderHom.id) (e) : f.collapse e = OrderHom.id := by
    rcases eq_or_ne e d with rfl | he
    exacts [h, h' e he]
  have iso {i : Fin (n + 1 + m)} (hi : n ≤ i.1) {a b : SimplexCategory} (θ : a ⟶ b) :
      IsIso ((sliceFunctor (place m d) K).map θ i) :=
    isIso_sliceFunctor_map (fun h => hi.not_gt ((congrArg Fin.val h).trans_lt d.2)) K θ
  refine ⟨f₁, f₂, g₀, g₁, g₂, hf₁, hf₂, hg₀, hg₁, hg₂, all hg₀' hg₀'', fun r M N' N e₁ e₂ => ?_⟩
  have : IsIso (f₁.index (Fin.castAdd m (Fin.last n))) := hf₁ ▸ iso (by simp) _
  have : IsIso (g₂.index (Fin.castAdd m (Fin.last n))) := hg₂ ▸ iso (by simp) _
  refine exists_map_eq_of_collapses hf₁'' hf₂'' (fun z => hf₁' ▸ h₁ z) (fun z => hf₂' ▸ h₂ z)
    (all hg₀' hg₀'') (all hg₁' hg₁'') (all hg₂' hg₂'') (fun i hi => hg₀ ▸ iso hi _) (fun z => ?_)
      ?_ ?_ (fun e he => ?_) e₁ e₂
  · rw [mem_range_cut_comb_iff]
    simp
  · intro z
    rw [mem_range_cut_comb_iff]
    simp
  · intro z
    rw [mem_range_cut_comb_iff]
    simp
  · ext z
    rw [mem_range_cut_comb_iff, mem_range_cut_comb_iff]
    simp [he]

end FactorizationHomology
