import Canon.Lemmas.MainEquivalence.Reducible.EdgePairs

/-!
# Values as colimits of values at deep objects, with weights

Let `e ⊣ S` be functors between `𝒞` and a monoidal category such that `S (e B)` is `B ⊗ A`, and let
both respect products with an object `V`.  Suppose that the value of `e M` is that at the colimit of
a sequence `Q (w + n) ⊗ B n` with steps `V ⊗ B n ⟶ B (n + 1)`.  If the maps from `e (B n)` to deep
objects are those from `Z` to their restrictions, then the maps from `e I` to `e M` are those from
`z` to `Z`.

## Main results

* `SatakeTheory.MainEquivalence.exists_addEquiv_of_telescopes`: the values.
-/

universe t w

open CategoryTheory Filter Function Limits MonoidalCategory Opposite Pretriangulated Triangulated
open Triangulated.CompactThick (stepTo_comp stepTo_self telescopeMap)

namespace SatakeTheory.MainEquivalence

variable {𝒥 𝒞 : Type*} [Category.{w} 𝒞] [Preadditive 𝒞] [HasZeroObject 𝒞] [HasShift 𝒞 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞] {s : TStructure 𝒞}
  {𝒪 : ℕ → ObjectProperty 𝒞} [∀ d, (𝒪 d).IsStableUnderShift ℤ]
  (h𝒪 : ∀ᶠ d in atTop, ∀ F, ∃ (A T : 𝒞) (a : A ⟶ F) (r : F ⟶ T) (δ : T ⟶ A⟦(1 : ℤ)⟧),
    Triangle.mk a r δ ∈ distTriang 𝒞 ∧ 𝒪 d T ∧ (𝒪 d).leftOrthogonal A)
  (h𝒪' : ∀ d b T, 𝒪 d T → 𝒪 d ((s.truncGT b).obj T))
  -- the functor to sheaves, its left adjoint, and the Hecke functor
  {𝒮 : Type*} [Category.{w} 𝒮] [Preadditive 𝒮] [HasZeroObject 𝒮] [HasShift 𝒮 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒮 n).Additive] [Pretriangulated 𝒮] [MonoidalCategory 𝒮]
  [HasCoproducts.{t} 𝒮]
  {S : 𝒞 ⥤ 𝒮} [S.CommShift ℤ] [S.IsTriangulated] {e : 𝒮 ⥤ 𝒞} [e.Additive] (adj : e ⊣ S)
  {I V A : 𝒮} [(tensorRight A ⋙ preadditiveCoyoneda.obj (op I)).IsHomological]
  [PreservesColimitsOfShape (Discrete (ULift.{t} ℕ))
    (tensorRight A ⋙ preadditiveCoyoneda.obj (op I))]
  (ν : e ⋙ S ≅ tensorRight A) {W W' : 𝒞 ⥤ 𝒞} (adjW : W ⊣ W')
  (hW : ∀ᶠ d in atTop, ∀ T, 𝒪 (d + 1) T → 𝒪 d (W'.obj T)) (w : W ⋙ S ≅ S ⋙ tensorLeft V)
  -- lines of degree `d`
  {Q : ℕ → 𝒮} [∀ d, (tensorLeft (Q d)).CommShift ℤ] [∀ d, (tensorLeft (Q d)).IsTriangulated]
  (κ : ∀ d, Q d ⟶ Q (d + 1) ⊗ V) {D : ℕ → 𝒮} {p : ∀ d, V ⊗ D d ⟶ D (d + 1)}
  {q : ∀ d, I ⟶ Q d ⊗ D d}
  (hq : ∀ d, q d ≫ κ d ▷ D d ≫ (α_ _ _ _).hom ≫ Q (d + 1) ◁ p d = q (d + 1))
  {m : ∀ d, W.obj (e.obj (D d)) ⟶ e.obj (D (d + 1))}
  (hm : ∀ d, V ◁ adj.unit.app (D d) ≫ w.inv.app _ ≫ S.map (m d) = p d ≫ adj.unit.app (D (d + 1)))
  (hS : ∀ b, ∀ᶠ d in atTop, ∀ A, s.le b A → (𝒪 d).leftOrthogonal A →
    ∀ f : I ⟶ Q d ⊗ S.obj A, f = 0)
  (hS' : ∀ b, ∀ᶠ d in atTop, ∀ T, s.le b T → 𝒪 d T →
    Bijective fun f : D d ⟶ S.obj T => q d ≫ Q d ◁ f)
  -- the restrictions
  {ℰ : ℕ → Type*} [∀ d, Category* (ℰ d)] [∀ d, Preadditive (ℰ d)] {P : ∀ d, 𝒞 ⥤ ℰ d}
  [∀ d, (P d).Additive] (hP : ∀ᶠ d in atTop, ∀ Y, ∃ T, 𝒪 d T ∧ Nonempty ((P d).obj T ≅ Y) ∧
    ∀ S, 𝒪 d S → ∀ f : (P d).obj S ⟶ (P d).obj T, ∃ g, (P d).map g = f)
  {𝒩 : Type*} [Category* 𝒩] [Preadditive 𝒩] {R : ∀ d, 𝒩 ⥤ ℰ d} [∀ d, (R d).Additive]
  (σ : ∀ d {Y : 𝒩} {T : 𝒞}, ((R (d + 1)).obj Y ⟶ (P (d + 1)).obj T) →
    ((R d).obj Y ⟶ (P d).obj (W'.obj T)))
  (hσ : ∀ᶠ d in atTop, ∀ {Y Y' T} (f : Y ⟶ Y') t, 𝒪 (d + 1) T →
    σ d (T := T) ((R (d + 1)).map f ≫ t) = (R d).map f ≫ σ d t)
  {z : 𝒩} (c₀ : ∀ d {T}, (e.obj (D d) ⟶ T) → ((R d).obj z ⟶ (P d).obj T))
  (hc₀ : ∀ᶠ d in atTop, IsDualPair (𝒪 d) (P d) (c₀ d) ∧ ∀ {T} r, 𝒪 (d + 1) T →
    c₀ d (adjW.homEquiv _ _ (m d ≫ r)) = σ d (c₀ (d + 1) (T := T) r))
  -- sheaves `B a n` of degree `wt a + n`
  {Z : 𝒥 → 𝒩} {wt : 𝒥 → ℕ} {B : 𝒥 → ℕ → 𝒮} {b : ∀ a n, V ⊗ B a n ⟶ B a (n + 1)}
  {g : ∀ a n, W.obj (e.obj (B a n)) ⟶ e.obj (B a (n + 1))}
  {ω : ∀ a n, S.obj (e.obj (B a n)) ≅ B a n ⊗ A} (hω : ∀ a n, S.map (g a n) ≫ (ω a (n + 1)).hom =
    w.hom.app _ ≫ V ◁ (ω a n).hom ≫ (α_ _ _ _).inv ≫ b a n ▷ A)
  {M : 𝒥 → 𝒮} {ρ : ∀ a {n d}, wt a + n = d → (Q d ⊗ B a n ⟶ M a)}
  (hM : ∀ a, ∃ (Y : 𝒮) (y : _ ⟶ Y) (δ : _) (φ : Y ⟶ M a),
    Triangle.mk (telescopeMap.{t} (fun n => Q (wt a + n) ⊗ B a n) fun n => κ (wt a + n) ▷ B a n ≫
      (α_ _ _ _).hom ≫ Q (wt a + n + 1) ◁ b a n) y δ ∈ distTriang 𝒮 ∧
    (∀ n, Sigma.ι (fun n : ULift.{t} ℕ => Q (wt a + n.down) ⊗ B a n.down) ⟨n⟩ ≫ y ≫ φ =
      ρ a (Eq.refl (wt a + n))) ∧ Bijective fun v : I ⟶ Y ⊗ A => v ≫ φ ▷ A)
  (c : ∀ a {n d}, wt a + n = d → ∀ {T}, (e.obj (B a n) ⟶ T) → ((R d).obj (Z a) ⟶ (P d).obj T))

include h𝒪 h𝒪' ν hW hω hq hm hS hS' hM hP hσ hc₀ in
/-- **Values as colimits, with weights**: the maps from `e I` to `e M` are the maps from `z` to `Z`
if `M` has the values of the colimit of objects `Q (w + n) ⊗ B n`. -/
theorem exists_addEquiv_of_telescopes
    (h : ∀ a, ∃ b' : ℤ, ∀ᶠ d in atTop, ∀ n (h : wt a + n = d), s.le b' (e.obj (B a n)) ∧
      (IsDualPair (𝒪 d) (P d) (c a h) ∧ ∀ {T} r, 𝒪 (d + 1) T →
        c a h (adjW.homEquiv _ _ (g a n ≫ r)) =
          σ d (c a (n := n + 1) (congrArg (· + 1) h) (T := T) r)) ∧
      Bijective ((R d).map : (z ⟶ Z a) → _)) :
    ∃ θ : ∀ a, (z ⟶ Z a) ≃+ (e.obj I ⟶ e.obj (M a)),
      ∀ {a a' : 𝒥} (f : Z a ⟶ Z a') (f' : M a ⟶ M a'), (∃ᶠ d in atTop,
        ∀ n n' (h : wt a + n = d) (h' : wt a' + n' = d), ∃ i : B a n ⟶ B a' n',
          (∀ {T} r, 𝒪 d T → c a h (e.map i ≫ r) = (R d).map f ≫ c a' h' (T := T) r) ∧
            S.map (e.map i) ≫ (ω a' n').hom = (ω a n).hom ≫ i ▷ A ∧
              Q d ◁ i ≫ ρ a' h' = ρ a h ≫ f') → ∀ x, θ a' (x ≫ f) = θ a x ≫ e.map f' := by
  -- the data in degree `d`
  let t {a : 𝒥} {n m : ℕ} (h : n + 1 = m) : V ⊗ B a n ⟶ B a m := h ▸ b a n
  let b₁ (d : ℕ) (a : 𝒥) : V ⊗ B a (d - wt a) ⟶ B a (d + 1 - wt a) :=
    if h : wt a ≤ d then t (by omega) else 0
  let t' {a : 𝒥} {n m : ℕ} (h : n + 1 = m) : W.obj (e.obj (B a n)) ⟶ e.obj (B a m) := h ▸ g a n
  let g₁ (d : ℕ) (a : 𝒥) : W.obj (e.obj (B a (d - wt a))) ⟶ e.obj (B a (d + 1 - wt a)) :=
    if h : wt a ≤ d then t' (by omega) else 0
  let ρ₁ (d : ℕ) (a : 𝒥) : Q d ⊗ B a (d - wt a) ⟶ M a :=
    if h : wt a ≤ d then ρ a (Nat.add_sub_of_le h) else 0
  let c₁ (d : ℕ) (a : 𝒥) {T : 𝒞} (r : e.obj (B a (d - wt a)) ⟶ T) : (R d).obj (Z a) ⟶ (P d).obj T :=
    if h : wt a ≤ d then c a (Nat.add_sub_of_le h) r else 0
  have hb {d : ℕ} {a : 𝒥} (hd : wt a ≤ d) : b₁ d a = t (by omega) := dif_pos hd
  have hg {d : ℕ} {a : 𝒥} (hd : wt a ≤ d) : g₁ d a = t' (by omega) := dif_pos hd
  have hρ {d : ℕ} {a : 𝒥} (hd : wt a ≤ d) : ρ₁ d a = ρ a (Nat.add_sub_of_le hd) := dif_pos hd
  have hc {d : ℕ} {a : 𝒥} (hd : wt a ≤ d) {T : 𝒞} (r : e.obj (B a (d - wt a)) ⟶ T) :
    c₁ d a r = c a (Nat.add_sub_of_le hd) r := dif_pos hd
  have hρ' {a : 𝒥} {n m d : ℕ} (h : wt a + n = d) (h₁ : n + 1 = m) (h₂ : wt a + m = d + 1) :
      κ d ▷ B a n ≫ (α_ _ _ _).hom ≫ Q (d + 1) ◁ t h₁ ≫ ρ a h₂ = ρ a h := by
    subst h h₁
    obtain ⟨Y, y, δ, φ, hy, hφ, -⟩ := hM a
    let s (n : ℕ) : Q (wt a + n) ⊗ B a n ⟶ Q (wt a + (n + 1)) ⊗ B a (n + 1) :=
      κ (wt a + n) ▷ B a n ≫ (α_ _ _ _).hom ≫ Q (wt a + n + 1) ◁ b a n
    have h₁ := CoarseFunctor.stepTo_ι_comp (s := s) (a := y) (comp_distTriang_mor_zero₁₂ _ hy)
      (Nat.le_succ n)
    rw [← stepTo_comp _ s le_rfl, stepTo_self, Category.id_comp] at h₁
    have h₂ : s n ≫ ρ a rfl = ρ a rfl := by
      rw [← hφ, ← hφ, ← reassoc_of% h₁]
    simpa [s] using h₂
  obtain ⟨θ, hθ⟩ := exists_addEquiv_of_isDualPair h𝒪 h𝒪' adj ν adjW hW w κ hq hm hS hS'
    (B := fun d a => B a (d - wt a)) (b := b₁) (g := g₁) (ω := fun d a => ω a _) (ρ := ρ₁)
    (fun a v => frequently_atTop.2 fun n => by
      obtain ⟨Y, y, δ, φ, hy, hφ, hφ'⟩ := hM a
      obtain ⟨m, hm, v', hv⟩ := exists_map_eq_of_telescope hy
        (tensorRight A ⋙ preadditiveCoyoneda.obj (op I)) hφ' hφ v n
      refine ⟨wt a + m, hm.trans (Nat.le_add_left _ _), ?_⟩
      have key : ∀ {m'} (h : wt a + m' = wt a + m), ∃ v' : I ⟶ (Q (wt a + m) ⊗ B a m') ⊗ A,
          v' ≫ ρ a h ▷ A = v := by
        intro m' h
        obtain rfl : m' = m := by omega
        exact ⟨v', hv⟩
      rw [hρ (Nat.le_add_right _ _)]
      exact key _)
    (fun a => (eventually_ge_atTop (wt a)).mono fun d hd hi => by
      obtain ⟨Y, y, δ, φ, hy, hφ, hφ'⟩ := hM a
      have hi {n d' : ℕ} (h : wt a + n = d') (hd' : d ≤ d') (v : I ⟶ (Q d' ⊗ B a n) ⊗ A)
          (hv : v ≫ (κ d' ▷ B a n ≫ (α_ _ _ _).hom ≫ Q (d' + 1) ◁ b a n) ▷ A = 0) : v = 0 := by
        obtain rfl : n = d' - wt a := by omega
        refine hi d' hd' v ?_
        rw [hb (by omega)]
        have key : ∀ {m} (h : d' - wt a + 1 = m), v ≫ (κ d' ▷ B a _ ≫ (α_ _ _ _).hom ≫
            Q (d' + 1) ◁ t h) ▷ A = 0 := by
          rintro _ rfl
          exact hv
        exact key _
      have key : ∀ {n} (h : wt a + n = d) (v : I ⟶ (Q d ⊗ B a n) ⊗ A), v ≫ ρ a h ▷ A = 0 →
          v = 0 := by
        rintro n rfl
        exact (injective_iff_map_eq_zero (AddCommGrpCat.Hom.hom _)).1 <|
          injective_map_of_telescope hy (tensorRight A ⋙ preadditiveCoyoneda.obj (op I)) hφ'
            hφ n fun m hm => (injective_iff_map_eq_zero (AddCommGrpCat.Hom.hom _)).2 fun v hv =>
              hi rfl (by omega) v hv
      rw [hρ hd]
      exact key _)
    hP σ hσ c₀ hc₀ c₁ fun a => (h a).imp fun b' h => (h.and (eventually_ge_atTop (wt a))).mono
      fun d ⟨h, hd⟩ => by
        obtain ⟨h₁, ⟨h₂, h₃⟩, h₄⟩ := h _ (Nat.add_sub_of_le hd)
        refine ⟨h₁, ⟨⟨fun hT => ?_, fun hT hT' r f => ?_⟩, fun {T} r hT => ?_⟩, h₄, ?_, ?_⟩
        · exact (congrArg Bijective (funext (hc hd))).mpr (h₂.bijective hT)
        · simpa only [hc hd] using h₂.map_comp hT hT' r f
        · rw [hc hd, hc (hd.trans (Nat.le_succ d)), hg hd]
          have key : ∀ {m} (h : d - wt a + 1 = m) (h' : wt a + m = d + 1) (r : e.obj (B a m) ⟶ T),
              c a (Nat.add_sub_of_le hd) (adjW.homEquiv _ _ (t' h ≫ r)) = σ d (c a h' r) := by
            rintro _ rfl h' r
            exact h₃ r hT
          exact key _ _ r
        · rw [hb hd, hg hd]
          have key : ∀ {m} (h : d - wt a + 1 = m), S.map (t' h) ≫ (ω a m).hom =
              w.hom.app _ ≫ V ◁ (ω a _).hom ≫ (α_ _ _ _).inv ≫ t h ▷ A := by
            rintro _ rfl
            exact hω a _
          exact key _
        · rw [hρ hd, hρ (hd.trans (Nat.le_succ d)), hb hd]
          exact hρ' _ _ _
  refine ⟨θ, fun {a a'} f f' hf => hθ f f' ?_⟩
  refine (hf.and_eventually (eventually_ge_atTop (wt a + wt a'))).mono fun d ⟨h, hd⟩ => ?_
  obtain ⟨i, h₁, h₂, h₃⟩ := h (d - wt a) (d - wt a') (by omega) (by omega)
  refine ⟨i, fun {T} r hT => ?_, h₂, ?_⟩
  · rw [hc (by omega), hc (by omega)]
    exact h₁ r hT
  · rw [hρ (by omega), hρ (by omega)]
    exact h₃

end SatakeTheory.MainEquivalence
