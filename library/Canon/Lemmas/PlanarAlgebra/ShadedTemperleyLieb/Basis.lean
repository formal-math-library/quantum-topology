/-
The Temperley–Lieb planar algebra on tangles whose discs hold single pairings.
-/
import Canon.PlanarAlgebra.Shaded.TemperleyLieb

/-!
# Tangles filled with single pairings

When every disc of a tangle holds one pairing with coefficient `1`, its value in the
Temperley–Lieb planar algebra is one pairing times a power of the loop value, and both are
computed by stacking pairings (`ShadedPlanar.temperleyLieb_act_single`).
-/

namespace ShadedPlanar

open TemperleyLiebB

variable {ι : Type} {X : ι → Colour} {s : Bool}

/-- The pairing drawn by a slice whose disc holds a given pairing. -/
def Slice.fillingDiagram (d : ∀ i, Diagram 0 (2 * (X i).2)) :
    (g : Slice ι) → Diagram g.inp (g.out X)
  | Slice.min _ => Diagram.arcUp
  | Slice.max _ => Diagram.arcDown
  | Slice.disc _ i => d i

/-- The pairing and the number of closed curves of a list of slices filled with pairings. -/
def stackDiagrams (d : ∀ i, Diagram 0 (2 * (X i).2)) :
    (a : ℕ) → (w : List (Slice ι)) → (b : ℕ) → Valid X s a w b → Diagram 0 a × ℕ →
      Diagram 0 b × ℕ
  | _, [], _, h, v => h ▸ v
  | a, g :: w, b, h, v =>
    let L : Diagram a (a - g.inp + g.out X) :=
      Diagram.cast (by have := h.1.pos_add_inp_le; omega) (by have := h.1.pos_add_inp_le; omega)
        (((Diagram.id g.pos).tensor (g.fillingDiagram d)).tensor
          (Diagram.id (a - g.pos - g.inp)))
    stackDiagrams d (a - g.inp + g.out X) w b h.2 (v.1.comp L, v.2 + v.1.loops L)

theorem layer_single {c : ℕ} (d : ∀ i, Diagram 0 (2 * (X i).2)) (g : Slice ι)
    (h : g.Fits X s c) :
    g.layer (fun i => Finsupp.single (d i) 1) h =
      Finsupp.single (Diagram.cast (by have := h.pos_add_inp_le; omega)
        (by have := h.pos_add_inp_le; omega)
        (((Diagram.id g.pos).tensor (g.fillingDiagram d)).tensor
          (Diagram.id (c - g.pos - g.inp)))) 1 := by
  have e : g.filling (fun i => Finsupp.single (d i) (1 : ℂ)) =
      Finsupp.single (g.fillingDiagram d) 1 := by cases g <;> rfl
  simp [Slice.layer, e, tensorLin, Finsupp.mapDomain_single]

theorem stackWord_single (δ : ℝ) (d : ∀ i, Diagram 0 (2 * (X i).2)) {a b : ℕ}
    (w : List (Slice ι)) (h : Valid X s a w b) (v : Diagram 0 a × ℕ) :
    stackWord δ (fun i => Finsupp.single (d i) 1) a w b h (Finsupp.single v.1 ((δ : ℂ) ^ v.2)) =
      Finsupp.single (stackDiagrams d a w b h v).1 ((δ : ℂ) ^ (stackDiagrams d a w b h v).2) := by
  induction w generalizing a with
  | nil => cases h; rfl
  | cons g w ih =>
    simp only [stackWord, stackDiagrams]
    rw [← ih h.2]
    congr 1
    rw [layer_single]
    simp [compose, pow_add]

/-- A tangle with single pairings in its discs gives one pairing times a power of the loop
value. -/
theorem temperleyLieb_act_single (δ : ℝ) {Y : Colour} (T : Picture X Y)
    (d : ∀ i, Diagram 0 (2 * (X i).2)) :
    (temperleyLieb δ).act T (fun i => Finsupp.single (d i) 1) =
      Finsupp.single (stackDiagrams d 0 T.word _ T.valid (Diagram.id 0, 0)).1
        ((δ : ℂ) ^ (stackDiagrams d 0 T.word _ T.valid (Diagram.id 0, 0)).2) := by
  show stackWord δ _ 0 T.word _ T.valid (Finsupp.single (Diagram.id 0) 1) = _
  rw [← pow_zero (δ : ℂ)]
  exact stackWord_single δ d T.word T.valid (Diagram.id 0, 0)

/-- A tangle without discs gives one pairing times a power of the loop value. -/
theorem temperleyLieb_act_nofun (δ : ℝ) {Y : Colour}
    (T : Picture (Empty.elim : Empty → Colour) Y) (x : ∀ i, TemperleyLiebSpace (Empty.elim i)) :
    (temperleyLieb δ).act T x =
      Finsupp.single (stackDiagrams nofun 0 T.word _ T.valid (Diagram.id 0, 0)).1
        ((δ : ℂ) ^ (stackDiagrams nofun 0 T.word _ T.valid (Diagram.id 0, 0)).2) := by
  rw [← temperleyLieb_act_single δ T nofun]
  exact congrArg _ (funext nofun)

/-- The value of a tangle without discs, from its computed pairing and number of loops. -/
theorem temperleyLieb_act_nofun_eq (δ : ℝ) {Y : Colour}
    (T : Picture (Empty.elim : Empty → Colour) Y) (x : ∀ i, TemperleyLiebSpace (Empty.elim i))
    {D : Diagram 0 (2 * Y.2)} {k : ℕ}
    (h : stackDiagrams nofun 0 T.word _ T.valid (Diagram.id 0, 0) = (D, k)) :
    (temperleyLieb δ).act T x = Finsupp.single D ((δ : ℂ) ^ k) := by
  rw [temperleyLieb_act_nofun, h]

/-- The value of a tangle filled with pairings, from its computed pairing and number of loops. -/
theorem temperleyLieb_act_single_eq (δ : ℝ) {Y : Colour} (T : Picture X Y)
    (d : ∀ i, Diagram 0 (2 * (X i).2)) {D : Diagram 0 (2 * Y.2)} {k : ℕ}
    (h : stackDiagrams d 0 T.word _ T.valid (Diagram.id 0, 0) = (D, k)) :
    (temperleyLieb δ).act T (fun i => Finsupp.single (d i) 1) = Finsupp.single D ((δ : ℂ) ^ k) := by
  rw [temperleyLieb_act_single, h]

end ShadedPlanar
