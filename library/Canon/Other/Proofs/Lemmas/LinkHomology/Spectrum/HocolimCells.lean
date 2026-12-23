import Canon.Other.Proofs.LinkHomology.Spectrum.HomotopyColimit
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.LocallyFinite

/-!
# Maps out of homotopy colimits, defined cell by cell

A map out of the homotopy colimit of a homotopy coherent diagram on a poset is a map on the cells
of each chain that respects the faces of the cubes of times and the base points. Such maps are
built by induction on the length of chains: the values on shorter chains prescribe a continuous
map on the boundary of each cell of the next length.
-/

noncomputable section

namespace Canon.LinkHomology.HomotopyCoherentDiagram

open scoped unitInterval
open Set

variable {P : Type} [PartialOrder P] {E : HomotopyCoherentDiagram P}

/-- The class of a point of the cell of a chain. -/
def cellClass (E : HomotopyCoherentDiagram P) (C : ChainBelow P) :
    C((Fin C.length → I) × E.space C.top, E.Hocolim) :=
  ⟨fun z => Quot.mk _ (.inl ⟨C, z⟩),
    continuous_quot_mk.comp (continuous_inl.comp (continuous_sigmaMk (i := C)))⟩

theorem cellClass_base (C : ChainBelow P) (t : Fin C.length → I) :
    E.cellClass C (t, E.base C.top) = Hocolim.basePoint E :=
  Quot.sound (.inr (.inr ⟨C, t, rfl, rfl⟩))

/-- Values on all cells, one continuous map for each chain. -/
abbrev CellFun (E : HomotopyCoherentDiagram P) (V : Type*) [TopologicalSpace V] :=
  ∀ C : ChainBelow P, C((Fin C.length → I) × E.space C.top, V)

variable {V : Type*} [TopologicalSpace V] {Φ : CellFun E V} {M : ℕ}

/-- The values respect the faces of the cubes of times of chains shorter than `M`. -/
structure IsGluedBelow (Φ : CellFun E V) (M : ℕ) : Prop where
  one : ∀ (x : P) (m : ℕ) (c : Fin (m + 1) → P) (h₁ : ∀ i, c i < x)
    (h₂ : ∀ i j, i < j → c j < c i) (i : Fin (m + 1)) (t : Fin (m + 1) → I) (y : E.space x),
    m + 1 < M → t i = 1 → Φ ⟨x, m + 1, c, h₁, h₂⟩ (t, y) =
      Φ (ChainBelow.removeNth c h₁ h₂ i) ((t ∘ i.succAbove : Fin m → I), y)
  zero : ∀ (C : ChainBelow P) (i : Fin C.length) (t : Fin C.length → I) (y : E.space C.top),
    C.length < M → t i = 0 → Φ C (t, y) =
      Φ (C.drop i) ((fun j : Fin (C.length - (i + 1)) => t ⟨i + 1 + j, by omega⟩),
        E.map (C.isChainBetween_take i) (t ∘ Fin.castLE i.isLt.le, y))

theorem CellFun.congr {x : P} {m m' : ℕ} (e : m' = m)
    {c : {c : Fin m → P // (∀ i, c i < x) ∧ ∀ i j, i < j → c j < c i}}
    {c' : {c : Fin m' → P // (∀ i, c i < x) ∧ ∀ i j, i < j → c j < c i}}
    (hcc : ∀ j, c'.1 j = c.1 (Fin.cast e j)) {t : Fin m → I} {t' : Fin m' → I}
    (htt : ∀ j, t' j = t (Fin.cast e j)) {y y' : E.space x} (hy : y' = y) :
    Φ ⟨x, m', c'⟩ (t', y') = Φ ⟨x, m, c⟩ (t, y) := by
  subst e hy
  obtain rfl : c' = c := Subtype.ext (funext hcc)
  obtain rfl : t' = t := funext htt
  rfl

theorem map_congr {x z : P} {m m' : ℕ} (e : m' = m) {c : Fin m → P} {c' : Fin m' → P}
    (hcc : ∀ j, c' j = c (Fin.cast e j)) (hc : IsChainBetween x c z)
    (hc' : IsChainBetween x c' z) {t : Fin m → I} {t' : Fin m' → I}
    (htt : ∀ j, t' j = t (Fin.cast e j)) (y : E.space x) :
    E.map hc' (t', y) = E.map hc (t, y) := by
  subst e
  obtain rfl : c' = c := funext hcc
  obtain rfl : t' = t := funext htt
  rfl

theorem IsGluedBelow.eq_of_eq_one (hΦ : IsGluedBelow Φ M) {x : P} {m m' : ℕ}
    (e : m' + 1 = m) (hm : m < M)
    {c : {c : Fin m → P // (∀ i, c i < x) ∧ ∀ i j, i < j → c j < c i}}
    {c' : {c : Fin m' → P // (∀ i, c i < x) ∧ ∀ i j, i < j → c j < c i}}
    {t : Fin m → I} {t' : Fin m' → I} (i : ℕ) (hi : i < m) (ht : t ⟨i, hi⟩ = 1)
    (hcc : ∀ j : Fin m', c'.1 j = c.1 ⟨if (j : ℕ) < i then j else j + 1, by split <;> omega⟩)
    (htt : ∀ j : Fin m', t' j = t ⟨if (j : ℕ) < i then j else j + 1, by split <;> omega⟩)
    (y : E.space x) :
    Φ ⟨x, m, c⟩ (t, y) = Φ ⟨x, m', c'⟩ (t', y) := by
  subst e
  refine (hΦ.one x m' c.1 c.2.1 c.2.2 ⟨i, hi⟩ t y hm ht).trans ?_
  have key : ∀ j : Fin m', (⟨i, hi⟩ : Fin (m' + 1)).succAbove j =
      ⟨if (j : ℕ) < i then j else j + 1, by split <;> omega⟩ := fun j => by
    ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs <;> simp
  exact (CellFun.congr rfl (fun j => by simp [hcc, key]) (fun j => by simp [htt, key])
    rfl).symm

theorem IsGluedBelow.eq_of_eq_zero (hΦ : IsGluedBelow Φ M) {x : P} {m mb ma : ℕ}
    (hm : m < M) {c : {c : Fin m → P // (∀ i, c i < x) ∧ ∀ i j, i < j → c j < c i}}
    {t : Fin m → I} (i : ℕ) (hi : i < m) (hmb : mb = i) (hma : ma = m - (i + 1)) {z : P}
    (hz : c.1 ⟨i, hi⟩ = z) (ht : t ⟨i, hi⟩ = 0) {cb : Fin mb → P}
    {ca : {c : Fin ma → P // (∀ i, c i < z) ∧ ∀ i j, i < j → c j < c i}}
    {hcb : IsChainBetween x cb z} {tb : Fin mb → I} {ta : Fin ma → I}
    (hcbc : ∀ j : Fin mb, cb j = c.1 ⟨j, by omega⟩)
    (hcac : ∀ j : Fin ma, ca.1 j = c.1 ⟨i + 1 + j, by omega⟩)
    (htb : ∀ j : Fin mb, tb j = t ⟨j, by omega⟩)
    (hta : ∀ j : Fin ma, ta j = t ⟨i + 1 + j, by omega⟩) (y : E.space x) :
    Φ ⟨x, m, c⟩ (t, y) = Φ ⟨z, ma, ca⟩ (ta, E.map hcb (tb, y)) := by
  subst hz hmb hma
  refine (hΦ.zero ⟨x, m, c⟩ ⟨mb, hi⟩ t y hm ht).trans ?_
  exact (CellFun.congr rfl (fun j => hcac j) (fun j => hta j)
    (map_congr rfl (fun j => hcbc j) _ hcb (fun j => htb j) y)).symm

variable (Φ) in
/-- The value prescribed on a face of the cube of times of a chain: the face where coordinate
`i` is `1` if `e` holds, and `0` otherwise. -/
def face (x : P) (N : ℕ) (c : {c : Fin N → P // (∀ i, c i < x) ∧ ∀ i j, i < j → c j < c i})
    (i : Fin N) : Bool → (Fin N → I) × E.space x → V
  | false, z => Φ ⟨c.1 i, N - (i + 1), fun j => c.1 ⟨i + 1 + j, by omega⟩,
        fun _ => c.2.2 _ _ (by simp only [Fin.lt_def]; omega),
        fun _ _ h => c.2.2 _ _ (by simp only [Fin.lt_def] at h ⊢; omega)⟩
      ((fun j : Fin (N - (i + 1)) => z.1 ⟨i + 1 + j, by omega⟩),
        E.map (x := x) (y := c.1 i) (c := c.1 ∘ Fin.castLE i.isLt.le)
          ⟨c.2.1 i, fun _ => c.2.1 _, fun j => c.2.2 _ _ j.isLt, fun _ _ h => c.2.2 _ _ h⟩
          (z.1 ∘ Fin.castLE i.isLt.le, z.2))
  | true, z => Φ ⟨x, N - 1,
      ⟨fun j : Fin (N - 1) => c.1 ⟨if (j : ℕ) < i then j else j + 1, by split <;> omega⟩,
        fun _ => c.2.1 _, fun j j' h => c.2.2 _ _ <| by
          simp only [Fin.lt_def] at h ⊢; split <;> split <;> omega⟩⟩
      ((fun j : Fin (N - 1) => z.1 ⟨if (j : ℕ) < i then j else j + 1, by split <;> omega⟩), z.2)

theorem continuous_face (x : P) (N : ℕ)
    (c : {c : Fin N → P // (∀ i, c i < x) ∧ ∀ i j, i < j → c j < c i}) (i : Fin N) :
    ∀ e, Continuous (face Φ x N c i e) := by
  have hsub : ∀ {a : ℕ} (f : Fin a → Fin N),
      Continuous fun z : (Fin N → I) × E.space x => fun j => z.1 (f j) := fun f => by fun_prop
  rintro (_ | _)
  · exact (Φ _).continuous.comp ((hsub _).prodMk
      ((E.map _).continuous.comp ((hsub _).prodMk continuous_snd)))
  · exact (Φ _).continuous.comp ((hsub _).prodMk continuous_snd)

theorem IsGluedBelow.face_eq_of_lt (hΦ : IsGluedBelow Φ M) (x : P) (N : ℕ)
    (hC : N = M) (c : Fin N → P) (h₁ : ∀ i, c i < x) (h₂ : ∀ i j, i < j → c j < c i)
    {i j : Fin N} (hij : i < j) {e e' : Bool} (t : Fin N → I) (y : E.space x)
    (hi : t i = if e then 1 else 0) (hj : t j = if e' then 1 else 0) :
    face Φ x N ⟨c, h₁, h₂⟩ i e (t, y) = face Φ x N ⟨c, h₁, h₂⟩ j e' (t, y) := by
  subst hC
  have hij' : (i : ℕ) < j := hij
  have hjM := j.isLt
  have hiM := i.isLt
  cases e <;> cases e' <;> simp only [Bool.false_eq_true, if_false, if_true] at hi hj
  · let cm : Fin ((j : ℕ) - (i + 1)) → P := fun q => c ⟨i + 1 + q, by omega⟩
    have hmid : IsChainBetween (c i) cm (c j) :=
      ⟨h₂ i j hij, fun q => h₂ _ _ (by show (i : ℕ) < i + 1 + q; omega),
        fun q => h₂ _ _ (by show (i : ℕ) + 1 + q < j; omega),
        fun p q h => h₂ _ _ (by show (i : ℕ) + 1 + p < i + 1 + q; omega)⟩
    refine (hΦ.eq_of_eq_zero (m := N - (i + 1))
      (c := ⟨fun q => c ⟨i + 1 + q, by omega⟩, fun q => h₂ _ _ (by show (i : ℕ) < i + 1 + q; omega),
        fun p q h => h₂ _ _ (by show (i : ℕ) + 1 + p < i + 1 + q; omega)⟩)
      (t := fun q => t ⟨i + 1 + q, by omega⟩)
      (by omega) (j - (i + 1)) (by omega)
      (mb := (j : ℕ) - (i + 1)) (ma := N - (j + 1)) rfl (by omega) (z := c j)
      (congrArg c (Fin.ext (by dsimp only; omega)))
      ((congrArg t (Fin.ext (by dsimp only; omega))).trans hj)
      (hcb := hmid) (ca := ⟨fun q => c ⟨j + 1 + q, by omega⟩,
        fun q => h₂ _ _ (by show (j : ℕ) < j + 1 + q; omega),
        fun p q h => h₂ _ _ (by show (j : ℕ) + 1 + p < j + 1 + q; omega)⟩)
      (tb := fun q => t ⟨i + 1 + q, by omega⟩) (ta := fun q => t ⟨j + 1 + q, by omega⟩)
      (fun _ => rfl) (fun q => congrArg c (Fin.ext (by dsimp only; omega)))
      (fun _ => rfl) (fun q => congrArg t (Fin.ext (by dsimp only; omega))) _).trans ?_
    refine CellFun.congr rfl (fun _ => rfl) (fun _ => rfl) ?_
    refine Eq.trans ?_ (E.map_zero (c := c ∘ Fin.castLE j.isLt.le)
      ⟨h₁ j, fun _ => h₁ _, fun q => h₂ _ _ q.isLt, fun _ _ h => h₂ _ _ h⟩ ⟨i, hij'⟩
      (t ∘ Fin.castLE j.isLt.le) hi y).symm
    refine (congrArg (fun p => E.map hmid (_, p)) ?_).trans
      (map_congr rfl (fun _ => rfl) _ hmid (fun _ => rfl) _)
    exact map_congr rfl (fun _ => rfl) _ _ (fun _ => rfl) y
  · refine (hΦ.eq_of_eq_one (m := N - (i + 1))
      (c := ⟨fun q => c ⟨i + 1 + q, by omega⟩, fun q => h₂ _ _ (by show (i : ℕ) < i + 1 + q; omega),
        fun p q h => h₂ _ _ (by show (i : ℕ) + 1 + p < i + 1 + q; omega)⟩)
      (t := fun q => t ⟨i + 1 + q, by omega⟩)
      (m' := N - (i + 1) - 1) (by omega) (by omega) (j - (i + 1)) (by omega)
      (c' := ⟨fun q => c ⟨i + 1 + (if (q : ℕ) < j - (i + 1) then (q : ℕ) else q + 1),
          by split <;> omega⟩,
        fun q => h₂ _ _ (by show (i : ℕ) < _; dsimp only; split <;> omega),
        fun p q h => h₂ _ _ (by
          have : (p : ℕ) < q := h
          show (_ : ℕ) < _
          dsimp only; split <;> split <;> omega)⟩)
      (t' := fun q => t ⟨i + 1 + (if (q : ℕ) < j - (i + 1) then (q : ℕ) else q + 1),
        by split <;> omega⟩)
      ((congrArg t (Fin.ext (by dsimp only; omega))).trans hj) (fun _ => rfl) (fun _ => rfl)
      _).trans ?_
    refine (hΦ.eq_of_eq_zero (m := N - 1)
      (c := ⟨fun q => c ⟨if (q : ℕ) < j then (q : ℕ) else q + 1, by split <;> omega⟩,
        fun _ => h₁ _, fun p q h => h₂ _ _ (by
          have : (p : ℕ) < q := h
          show (_ : ℕ) < _
          dsimp only; split <;> split <;> omega)⟩)
      (t := fun q => t ⟨if (q : ℕ) < j then (q : ℕ) else q + 1, by split <;> omega⟩)
      (mb := (i : ℕ)) (ma := N - (i + 1) - 1) (by omega) i (by omega) rfl
      (by omega) (z := c i) (congrArg c (Fin.ext (by dsimp only; split <;> omega)))
      ((congrArg t (Fin.ext (by dsimp only; split <;> omega))).trans hi)
      (hcb := ⟨h₁ i, fun _ => h₁ _, fun q => h₂ _ _ q.isLt, fun _ _ h => h₂ _ _ h⟩)
      (tb := t ∘ Fin.castLE i.isLt.le)
      (fun q => congrArg c (Fin.ext (by
        have := q.isLt; simp only [Fin.val_castLE]; split <;> omega)))
      (fun q => congrArg c (Fin.ext (by dsimp only; split <;> split <;> omega)))
      (fun q => congrArg t (Fin.ext (by
        have := q.isLt; simp only [Fin.val_castLE]; split <;> omega)))
      (fun q => congrArg t (Fin.ext (by dsimp only; split <;> split <;> omega))) y).symm
  · let cb : Fin ((j : ℕ) - 1) → P := fun q =>
      c ⟨if (q : ℕ) < i then (q : ℕ) else q + 1, by split <;> omega⟩
    have hcb : IsChainBetween x cb (c j) :=
      ⟨h₁ j, fun _ => h₁ _, fun q => h₂ _ _ (by
          have := q.isLt
          show (_ : ℕ) < _
          dsimp only; split <;> omega),
        fun p q h => h₂ _ _ (by
          have : (p : ℕ) < q := h
          show (_ : ℕ) < _
          dsimp only; split <;> split <;> omega)⟩
    let tb : Fin ((j : ℕ) - 1) → I := fun q =>
      t ⟨if (q : ℕ) < i then (q : ℕ) else q + 1, by split <;> omega⟩
    refine (hΦ.eq_of_eq_zero (m := N - 1)
      (c := ⟨fun q => c ⟨if (q : ℕ) < i then (q : ℕ) else q + 1, by split <;> omega⟩,
        fun _ => h₁ _, fun p q h => h₂ _ _ (by
          have : (p : ℕ) < q := h
          show (_ : ℕ) < _
          dsimp only; split <;> split <;> omega)⟩)
      (t := fun q => t ⟨if (q : ℕ) < i then (q : ℕ) else q + 1, by split <;> omega⟩)
      (mb := (j : ℕ) - 1) (ma := N - (j + 1)) (by omega) (j - 1) (by omega)
      rfl (by omega) (z := c j) (congrArg c (Fin.ext (by dsimp only; split <;> omega)))
      ((congrArg t (Fin.ext (by dsimp only; split <;> omega))).trans hj)
      (hcb := hcb) (tb := tb)
      (ca := ⟨fun q => c ⟨j + 1 + q, by omega⟩,
        fun q => h₂ _ _ (by show (j : ℕ) < j + 1 + q; omega),
        fun p q h => h₂ _ _ (by show (j : ℕ) + 1 + p < j + 1 + q; omega)⟩)
      (ta := fun q => t ⟨j + 1 + q, by omega⟩) (fun _ => rfl)
      (fun q => congrArg c (Fin.ext (by dsimp only; split <;> omega)))
      (fun _ => rfl) (fun q => congrArg t (Fin.ext (by dsimp only; split <;> omega))) y).trans ?_
    refine CellFun.congr rfl (fun _ => rfl) (fun _ => rfl) ?_
    have hcast : ((j : ℕ) - 1) + 1 = j := by omega
    have hfull : IsChainBetween x (fun q : Fin ((j : ℕ) - 1 + 1) => c ⟨q, by omega⟩) (c j) :=
      ⟨h₁ j, fun _ => h₁ _, fun q => h₂ _ _ (by show (q : ℕ) < j; omega),
        fun p q h => h₂ _ _ (by show (p : ℕ) < q; exact h)⟩
    refine Eq.trans ?_ (map_congr (c := c ∘ Fin.castLE j.isLt.le) (t := t ∘ Fin.castLE j.isLt.le)
      (t' := fun q => t ⟨q, by omega⟩) hcast (fun _ => rfl) _ hfull (fun _ => rfl) y)
    refine Eq.trans ?_ (E.map_one hfull ⟨i, by omega⟩ (fun q => t ⟨q, by omega⟩) hi y).symm
    refine map_congr rfl (fun q => ?_) _ hcb (fun q => ?_) y <;>
      simp only [cb, tb, Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc] <;>
      congr 1 <;> ext <;> split_ifs <;> simp_all
  · refine (hΦ.eq_of_eq_one (m := N - 1)
      (c := ⟨fun q => c ⟨if (q : ℕ) < i then (q : ℕ) else q + 1, by split <;> omega⟩,
        fun _ => h₁ _, fun p q h => h₂ _ _ (by
          have : (p : ℕ) < q := h
          show (_ : ℕ) < _
          dsimp only; split <;> split <;> omega)⟩)
      (t := fun q => t ⟨if (q : ℕ) < i then (q : ℕ) else q + 1, by split <;> omega⟩)
      (m' := N - 2) (by omega) (by omega) (j - 1) (by omega)
      (c' := ⟨fun q => c ⟨if (q : ℕ) < i then (q : ℕ) else if (q : ℕ) + 1 < j then q + 1 else q + 2,
          by split_ifs <;> omega⟩,
        fun _ => h₁ _, fun p q h => h₂ _ _ (by
          have : (p : ℕ) < q := h
          show (_ : ℕ) < _
          dsimp only; split_ifs <;> omega)⟩)
      (t' := fun q => t ⟨if (q : ℕ) < i then (q : ℕ) else if (q : ℕ) + 1 < j then q + 1 else q + 2,
        by split_ifs <;> omega⟩)
      ((congrArg t (Fin.ext (by dsimp only; split <;> omega))).trans hj)
      (fun q => congrArg c (Fin.ext (by dsimp only; split_ifs <;> omega)))
      (fun q => congrArg t (Fin.ext (by dsimp only; split_ifs <;> omega))) y).trans ?_
    exact (hΦ.eq_of_eq_one (m := N - 1)
      (c := ⟨fun q => c ⟨if (q : ℕ) < j then (q : ℕ) else q + 1, by split <;> omega⟩,
        fun _ => h₁ _, fun p q h => h₂ _ _ (by
          have : (p : ℕ) < q := h
          show (_ : ℕ) < _
          dsimp only; split <;> split <;> omega)⟩)
      (t := fun q => t ⟨if (q : ℕ) < j then (q : ℕ) else q + 1, by split <;> omega⟩)
      (by omega) (by omega) i (by omega)
      ((congrArg t (Fin.ext (by dsimp only; split <;> omega))).trans hi)
      (fun q => congrArg c (Fin.ext (by dsimp only; split_ifs <;> omega)))
      (fun q => congrArg t (Fin.ext (by dsimp only; split_ifs <;> omega))) y).symm

theorem succAbove_eq_ite {N : ℕ} (i : Fin (N + 1)) (j : Fin N) :
    i.succAbove j = ⟨if (j : ℕ) < i then j else j + 1, by split <;> omega⟩ := by
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

theorem face_true (x : P) {m : ℕ} (c : Fin (m + 1) → P) (h₁ : ∀ i, c i < x)
    (h₂ : ∀ i j, i < j → c j < c i) (i : Fin (m + 1)) (z : (Fin (m + 1) → I) × E.space x) :
    face Φ x (m + 1) ⟨c, h₁, h₂⟩ i true z =
      Φ (ChainBelow.removeNth c h₁ h₂ i) ((z.1 ∘ i.succAbove : Fin m → I), z.2) :=
  (CellFun.congr rfl (fun j => by simp [succAbove_eq_ite]) (fun j => by simp [succAbove_eq_ite])
    rfl).symm

/-- A point of a face is the class of a point of the cell of a shorter chain, whose value is the
one prescribed on the face. -/
theorem exists_face_eq (Φ : CellFun E V) (C : ChainBelow P) (i : Fin C.length) (e : Bool)
    {z : (Fin C.length → I) × E.space C.top} (h : z.1 i = if e then 1 else 0) :
    ∃ C' z', C'.length < C.length ∧ face Φ C.top C.length C.2.2 i e z = Φ C' z' ∧
      E.cellClass C z = E.cellClass C' z' := by
  obtain ⟨x, N, c, h₁, h₂⟩ := C
  obtain ⟨t, y⟩ := z
  cases e
  · exact ⟨_, _, Nat.sub_lt i.pos (Nat.succ_pos _), rfl,
      Quot.sound (.inr (.inl ⟨⟨x, N, c, h₁, h₂⟩, i, t, y, h, rfl, rfl⟩))⟩
  · change Fin N at i
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, (Nat.sub_add_cancel i.pos).symm⟩
    exact ⟨ChainBelow.removeNth c h₁ h₂ i, (t ∘ i.succAbove, y), Nat.lt_succ_self m,
      face_true x c h₁ h₂ i (t, y),
      Quot.sound (.inl ⟨x, m, c, h₁, h₂, i, t, y, h, rfl, rfl⟩)⟩

variable (E) in
/-- The boundary of a cell with a further closed set in the space at its top. -/
def cellBoundary (C : ChainBelow P) (A : Set (E.space C.top)) :
    Set ((Fin C.length → I) × E.space C.top) :=
  {z | (∃ i, z.1 i = 0 ∨ z.1 i = 1) ∨ z.2 ∈ A}

theorem mem_cellBoundary_face {C : ChainBelow P} {A : Set (E.space C.top)} {i : Fin C.length}
    {e : Bool} {z : (Fin C.length → I) × E.space C.top} (h : z.1 i = if e then 1 else 0) :
    z ∈ E.cellBoundary C A := by
  cases e
  · exact .inl ⟨i, .inl h⟩
  · exact .inl ⟨i, .inr h⟩

/-- The values on shorter chains prescribe a continuous map on the boundary of a cell, which may
be prescribed further on a closed set of the space at its top where it agrees with them. -/
theorem IsGluedBelow.exists_boundary (hΦ : IsGluedBelow Φ M) (C : ChainBelow P)
    (hC : C.length = M) {A : Set (E.space C.top)} (hA : IsClosed A)
    (κ : C((Fin C.length → I) × E.space C.top, V))
    (hκ : ∀ i e z, z.1 i = (if e then 1 else 0) → z.2 ∈ A →
      face Φ C.top C.length C.2.2 i e z = κ z) :
    ∃ g : C(E.cellBoundary C A, V), (∀ z, z.1.2 ∈ A → g z = κ z.1) ∧
      ∀ i e z, z.1.1 i = (if e then 1 else 0) →
        g z = face Φ C.top C.length C.2.2 i e z.1 := by
  classical
  obtain ⟨x, N, c, h₁, h₂⟩ := C
  let piece : Option (Fin N × Bool) → (Fin N → I) × E.space x → V := fun q =>
    q.elim κ fun q => face Φ x N ⟨c, h₁, h₂⟩ q.1 q.2
  let S : Option (Fin N × Bool) → Set ((Fin N → I) × E.space x) := fun q =>
    q.elim {z | z.2 ∈ A} fun q => {z | z.1 q.1 = if q.2 then 1 else 0}
  have hagree : ∀ q q' z, z ∈ S q → z ∈ S q' → piece q z = piece q' z := by
    rintro (- | ⟨i, e⟩) (- | ⟨j, e'⟩) z hq hq'
    · rfl
    · exact (hκ j e' z hq' hq).symm
    · exact hκ i e z hq hq'
    · rcases lt_trichotomy i j with h | rfl | h
      · exact hΦ.face_eq_of_lt x N hC c h₁ h₂ h z.1 z.2 hq hq'
      · have := (hq : z.1 i = _).symm.trans hq'
        cases e <;> cases e' <;> simp_all
      · exact (hΦ.face_eq_of_lt x N hC c h₁ h₂ h z.1 z.2 hq' hq).symm
  have hmem : ∀ z ∈ E.cellBoundary ⟨x, N, c, h₁, h₂⟩ A, ∃ q, z ∈ S q := by
    rintro z (⟨i, h | h⟩ | h)
    · exact ⟨some (i, false), h⟩
    · exact ⟨some (i, true), h⟩
    · exact ⟨none, h⟩
  let g : E.cellBoundary ⟨x, N, c, h₁, h₂⟩ A → V := fun z => piece (hmem z.1 z.2).choose z.1
  have hg : ∀ q z, z.1 ∈ S q → g z = piece q z.1 := fun q z h =>
    hagree _ _ _ (hmem z.1 z.2).choose_spec h
  refine ⟨⟨g, ?_⟩, fun z h => hg none z h, fun i e z h => hg (some (i, e)) z h⟩
  refine (locallyFinite_of_finite fun q => (Subtype.val ⁻¹' S q : Set _)).continuous
    (eq_univ_of_forall fun z => mem_iUnion.2 (hmem z.1 z.2)) (fun q => ?_) fun q => ?_
  · refine IsClosed.preimage continuous_subtype_val ?_
    rcases q with - | q
    · exact hA.preimage continuous_snd
    · exact isClosed_eq ((continuous_apply _).comp continuous_fst) continuous_const
  · refine (Continuous.comp ?_ continuous_subtype_val).continuousOn.congr fun z hz => hg q z hz
    rcases q with - | q
    · exact κ.continuous
    · exact continuous_face x N _ q.1 q.2

/-- Values with a property that depends only on the values on shorter chains, built by induction
on the length of chains. -/
theorem exists_glued (Q : CellFun E V → ∀ C : ChainBelow P,
      C((Fin C.length → I) × E.space C.top, V) → Prop)
    (hQ : ∀ Φ Φ' C f, (∀ C', C'.length < C.length → Φ' C' = Φ C') → Q Φ C f → Q Φ' C f)
    (step : ∀ Φ C, IsGluedBelow Φ C.length → (∀ C', C'.length < C.length → Q Φ C' (Φ C')) →
      ∃ f : C((Fin C.length → I) × E.space C.top, V),
        (∀ i e z, z.1 i = (if e then 1 else 0) → f z = face Φ C.top C.length C.2.2 i e z) ∧
          Q Φ C f)
    (v₀ : V) : ∃ Φ : CellFun E V, (∀ M, IsGluedBelow Φ M) ∧ ∀ C, Q Φ C (Φ C) := by
  classical
  let Good : CellFun E V → ℕ → Prop := fun Φ M =>
    IsGluedBelow Φ M ∧ ∀ C, C.length < M → Q Φ C (Φ C)
  have hsucc : ∀ Φ M, Good Φ M → ∃ Ψ, Good Ψ (M + 1) ∧ ∀ C, C.length ≠ M → Ψ C = Φ C := by
    rintro Φ M ⟨hΦ, hq⟩
    choose f hfaces hfQ using fun (C : ChainBelow P) (h : C.length = M) =>
      step Φ C (h ▸ hΦ) (fun C' hC' => hq C' (h ▸ hC'))
    let Ψ : CellFun E V := fun C => if h : C.length = M then f C h else Φ C
    have hne : ∀ C : ChainBelow P, C.length ≠ M → Ψ C = Φ C := fun C h => dif_neg h
    have heq : ∀ (C : ChainBelow P) (h : C.length = M), Ψ C = f C h := fun C h => dif_pos h
    refine ⟨Ψ, ⟨⟨fun x m c h₁ h₂ i t y hm ht => ?_, fun C i t y hm ht => ?_⟩, fun C hm => ?_⟩, hne⟩
    · rw [hne (ChainBelow.removeNth c h₁ h₂ i) (by show m ≠ M; omega)]
      by_cases h : m + 1 = M
      · rw [heq ⟨x, m + 1, c, h₁, h₂⟩ h]
        exact (hfaces ⟨x, m + 1, c, h₁, h₂⟩ h i true (t, y) (by simpa using ht)).trans
          (face_true x c h₁ h₂ i (t, y))
      · rw [hne ⟨x, m + 1, c, h₁, h₂⟩ h]
        exact hΦ.one x m c h₁ h₂ i t y (by omega) ht
    · have hi := i.pos
      rw [hne (C.drop i) (by show C.length - (i + 1) ≠ M; omega)]
      by_cases h : C.length = M
      · rw [heq C h]
        exact (hfaces C h i false (t, y) (by simpa using ht))
      · rw [hne C h]
        exact hΦ.zero C i t y (by omega) ht
    · refine hQ Φ Ψ C _ (fun C' hC' => hne C' (by omega)) ?_
      by_cases h : C.length = M
      · rw [heq C h]; exact hfQ C h
      · rw [hne C h]; exact hq C (by omega)
  have h0 : Good (fun _ => .const _ v₀) 0 :=
    ⟨⟨fun _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  let seq : ∀ M, {Φ : CellFun E V // Good Φ M} := fun M =>
    Nat.recOn M ⟨_, h0⟩ fun M p =>
      ⟨(hsucc p.1 M p.2).choose, (hsucc p.1 M p.2).choose_spec.1⟩
  have hstep : ∀ M (C : ChainBelow P), C.length ≠ M → (seq (M + 1)).1 C = (seq M).1 C :=
    fun M C h => (hsucc _ M (seq M).2).choose_spec.2 C h
  have hstab : ∀ (C : ChainBelow P) M, C.length < M →
      (seq (C.length + 1)).1 C = (seq M).1 C := by
    intro C M hM
    induction M with
    | zero => omega
    | succ M ih =>
      rcases (Nat.lt_succ_iff.1 hM).lt_or_eq with h | h
      · rw [hstep M C h.ne]; exact ih h
      · subst h; rfl
  refine ⟨fun C => (seq (C.length + 1)).1 C, fun M => ⟨fun x m c h₁ h₂ i t y hm ht => ?_,
    fun C i t y hm ht => ?_⟩, fun C => ?_⟩
  · simp only [hstab ⟨x, m + 1, c, h₁, h₂⟩ M hm,
      hstab (ChainBelow.removeNth c h₁ h₂ i) M (by show m < M; omega)]
    exact (seq M).2.1.one x m c h₁ h₂ i t y hm ht
  · simp only [hstab C M hm, hstab (C.drop i) M (by show C.length - (i + 1) < M; omega)]
    exact (seq M).2.1.zero C i t y hm ht
  · exact hQ _ _ C _ (fun C' hC' => hstab C' (C.length + 1) (by omega))
      ((seq (C.length + 1)).2.2 C (Nat.lt_succ_self _))

/-- Values that respect all faces and are constant at the base points descend to the homotopy
colimit. -/
theorem exists_lift (hΦ : ∀ M, IsGluedBelow Φ M) (v₀ : V)
    (hbase : ∀ C t, Φ C (t, E.base C.top) = v₀) :
    ∃ ψ : C(E.Hocolim, V), (∀ C z, ψ (E.cellClass C z) = Φ C z) ∧
      ψ (Hocolim.basePoint E) = v₀ := by
  refine ⟨⟨Quot.lift (Sum.elim (fun z => Φ z.1 z.2) fun _ => v₀) ?_, continuous_quot_lift _
    (continuous_sumElim.2 ⟨continuous_sigma fun C => (Φ C).continuous, continuous_const⟩)⟩,
    fun _ _ => rfl, rfl⟩
  rintro _ _ (⟨x, m, c, h₁, h₂, i, t, p, ht, rfl, rfl⟩ | ⟨C, i, t, p, ht, rfl, rfl⟩ |
    ⟨C, t, rfl, rfl⟩)
  · exact (hΦ (m + 2)).one x m c h₁ h₂ i t p (Nat.lt_succ_self _) ht
  · exact (hΦ (C.length + 1)).zero C i t p (Nat.lt_succ_self _) ht
  · exact hbase C t

end Canon.LinkHomology.HomotopyCoherentDiagram

end
