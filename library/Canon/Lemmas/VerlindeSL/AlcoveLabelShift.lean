/-
The simple objects of the alcove diagrams of the Verlinde category and full columns.
-/
import Canon.Lemmas.KazhdanWenzl.AlcoveAddColumn
import Canon.Lemmas.VerlindeSL.SimpleCount

/-!
# Full columns in the alcove Pieri system of the Verlinde category

Let `q ^ 2` have order `l > n ≥ 2` and let `P` be a Pieri system of the vector object of
`Ver q n` on the alcove diagrams in which the summand of a path is cut out by the class of the
idempotent of the path on words (`VerlindeSL.Ver.exists_alcovePieri_idem`).

* `VerlindeSL.Ver.wordHom`: the class, between tensor powers of the vector object, of a map
  between comodules of words of any two lengths.
* `VerlindeSL.Ver.nonempty_iso_addCol`: the object of a diagram with a column of `n` cells
  added is the object of the diagram.
* `VerlindeSL.Ver.exists_iso_reduced`: the object of every diagram is the object of a diagram
  with fewer than `n` rows.
* `VerlindeSL.Ver.nonempty_iso_iff_rowDiff_eq`: two objects are isomorphic exactly when the
  diagrams have the same differences of successive rows.
* `VerlindeSL.Ver.eq_of_iso_reduced`: diagrams with fewer than `n` rows and isomorphic objects
  are equal. So the simple objects are labelled without repetition by these diagrams, whose
  first row has at most `l - n` cells: Blanchet's set `Γ(n, l - n)`.
-/

open CategoryTheory MonoidalCategory QuantumGroup KazhdanWenzl

namespace KazhdanWenzl.Alc

variable {n l : ℕ}

/-- An alcove diagram whose `n`-th row is empty has fewer than `n` rows. -/
theorem colLen_lt_of_rowLen_eq_zero (hn : 1 ≤ n) {m : ℕ} (μ : Alc n l m)
    (h : μ.1.1.rowLen (n - 1) = 0) : μ.1.1.colLen 0 < n := by
  by_contra hlt
  have h1 : (n - 1, 0) ∈ μ.1.1 := YoungDiagram.mem_iff_lt_colLen.2 (by omega)
  rw [YoungDiagram.mem_iff_lt_rowLen] at h1
  omega

/-- A Young diagram with fewer than `n` rows whose first row has at most `l - n` cells, as an
alcove diagram. -/
def ofReduced (μ : YoungDiagram) (h₁ : μ.colLen 0 < n) (h₂ : μ.rowLen 0 ≤ l - n) :
    Alc n l μ.card :=
  ⟨⟨μ, rfl, h₁.le⟩, h₂.trans (Nat.le_add_left _ _)⟩

@[simp]
theorem ofReduced_val (μ : YoungDiagram) (h₁ : μ.colLen 0 < n) (h₂ : μ.rowLen 0 ≤ l - n) :
    (ofReduced μ h₁ h₂).1.1 = μ :=
  rfl

/-- An alcove diagram with a column added has the same differences of successive rows. -/
theorem rowDiff_addCol {m : ℕ} (μ : Alc n l m) : (addCol μ).rowDiff = μ.rowDiff := by
  funext i
  have hi := i.isLt
  simp only [rowDiff, rowLen_addCol]
  rw [if_pos (by omega), if_pos (by omega)]
  omega

/-- Alcove diagrams with empty `n`-th row and the same differences of successive rows are
equal. -/
theorem eq_of_rowDiff_eq (hn : 1 ≤ n) {m m' : ℕ} (μ : Alc n l m) (μ' : Alc n l m')
    (h : μ.rowDiff = μ'.rowDiff) (hμ : μ.1.1.rowLen (n - 1) = 0)
    (hμ' : μ'.1.1.rowLen (n - 1) = 0) : μ.1.1 = μ'.1.1 := by
  have key : ∀ d i, i + d = n - 1 → μ.1.1.rowLen i = μ'.1.1.rowLen i := by
    intro d
    induction d with
    | zero =>
      intro i hi
      obtain rfl : i = n - 1 := by omega
      rw [hμ, hμ']
    | succ d ih =>
      intro i hi
      have h1 := ih (i + 1) (by omega)
      have h2 : μ.1.1.rowLen i - μ.1.1.rowLen (i + 1) =
          μ'.1.1.rowLen i - μ'.1.1.rowLen (i + 1) := congrFun h ⟨i, by omega⟩
      have := μ.1.1.rowLen_anti i (i + 1) (Nat.le_succ i)
      have := μ'.1.1.rowLen_anti i (i + 1) (Nat.le_succ i)
      omega
  refine SetLike.ext fun x => ?_
  by_cases hx : x.1 < n
  · rw [YoungDiagram.mem_iff_lt_rowLen (μ := μ.1.1) (i := x.1) (j := x.2),
      YoungDiagram.mem_iff_lt_rowLen (μ := μ'.1.1) (i := x.1) (j := x.2),
      key (n - 1 - x.1) x.1 (by omega)]
  · exact ⟨fun h => absurd (μ.fst_lt h) hx, fun h => absurd (μ'.fst_lt h) hx⟩

end KazhdanWenzl.Alc

namespace VerlindeSL

variable (q : ℂˣ) (n : ℕ)

/-- The class, between tensor powers of the vector object of the Verlinde category, of a map
between comodules of words of any two lengths. -/
noncomputable def Ver.wordHom {m m' : ℕ}
    (f : OqSL.wordComodule q n m ⟶ OqSL.wordComodule q n m') :
    lpow (vectorClass q n) m ⟶ lpow (vectorClass q n) m' :=
  (Ver.powIso q n m).inv ≫
    (negligibleIdeal q n).quotientFunctor.map
      (ObjectProperty.homMk ((OqSL.wordLpowIso q n m).inv ≫ f ≫
        (OqSL.wordLpowIso q n m').hom) : tiltingPow q n m ⟶ tiltingPow q n m') ≫
    (Ver.powIso q n m').hom

/-- The class of a composite of maps between comodules of words is the composite of the
classes. -/
theorem Ver.wordHom_comp {m m' m'' : ℕ}
    (f : OqSL.wordComodule q n m ⟶ OqSL.wordComodule q n m')
    (g : OqSL.wordComodule q n m' ⟶ OqSL.wordComodule q n m'') :
    Ver.wordHom q n (f ≫ g) = Ver.wordHom q n f ≫ Ver.wordHom q n g := by
  have e : (ObjectProperty.homMk ((OqSL.wordLpowIso q n m).inv ≫ (f ≫ g) ≫
        (OqSL.wordLpowIso q n m'').hom) : tiltingPow q n m ⟶ tiltingPow q n m'') =
      (ObjectProperty.homMk ((OqSL.wordLpowIso q n m).inv ≫ f ≫
        (OqSL.wordLpowIso q n m').hom) : tiltingPow q n m ⟶ tiltingPow q n m') ≫
      ObjectProperty.homMk ((OqSL.wordLpowIso q n m').inv ≫ g ≫
        (OqSL.wordLpowIso q n m'').hom) := by
    ext
    simp
  rw [Ver.wordHom, Ver.wordHom, Ver.wordHom, e, Functor.map_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The class of an endomorphism of a comodule of words is `VerlindeSL.Ver.wordEnd` of it. -/
theorem Ver.wordHom_eq_wordEnd {m : ℕ} (f : End (OqSL.wordComodule q n m)) :
    Ver.wordHom q n f = Ver.wordEnd q n m f := by
  rw [Ver.wordEnd_apply, Ver.powEnd_apply]
  rfl

variable {q n}

section Pieri

variable {l : ℕ} {P : PieriSystem ℂ (Ver.vectorObj q n) (Alc n l) (Alc.edge n l)}

/-- **A column of `n` cells does not change the object.** In a Pieri system whose summands are
cut out by the classes of the idempotents of the paths, the object of a diagram with a column of
`n` cells added is isomorphic to the object of the diagram: the two idempotents are conjugate by
the determinant functional and the determinant vector. -/
theorem Ver.nonempty_iso_addCol (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l)
    (hidem : ∀ m μ (s : PieriPath (Alc.edge n l) m μ),
      P.proj m μ s ≫ P.incl m μ s = Ver.wordEnd q n m (alcoveIdem q n l m μ s))
    (m : ℕ) (μ : Alc n l m) : Nonempty (P.T (n + m) (Alc.addCol μ) ≅ P.T m μ) := by
  obtain ⟨s⟩ := Alc.nonempty_pieriPath (n := n) (l := l) hn hnl m μ
  obtain ⟨ι, ρ, hιρ, hp⟩ := exists_pathIdem_eq_of_isColumnShift (q := q) (by omega : n ≠ 0)
    (hl ▸ hnl) (Alc.isColumnShift_pathStd hnl s)
  set s' := Alc.addColPath hnl s
  have hp' : alcoveIdem q n l (n + m) (Alc.addCol μ) s' =
      ρ ≫ alcoveIdem q n l m μ s ≫ ι := hp
  let R : lpow (Ver.vectorObj q n) (n + m) ⟶ lpow (Ver.vectorObj q n) m := Ver.wordHom q n ρ
  let I : lpow (Ver.vectorObj q n) m ⟶ lpow (Ver.vectorObj q n) (n + m) := Ver.wordHom q n ι
  have e1 : P.proj m μ s ≫ P.incl m μ s = Ver.wordHom q n (alcoveIdem q n l m μ s) :=
    (hidem m μ s).trans (Ver.wordHom_eq_wordEnd q n _).symm
  have e2 : P.proj (n + m) (Alc.addCol μ) s' ≫ P.incl (n + m) (Alc.addCol μ) s' =
      R ≫ (P.proj m μ s ≫ P.incl m μ s) ≫ I := by
    rw [e1, hidem, ← Ver.wordHom_eq_wordEnd, hp', Ver.wordHom_comp, Ver.wordHom_comp]
    rfl
  have e3 : I ≫ R = 𝟙 _ := by
    change Ver.wordHom q n ι ≫ Ver.wordHom q n ρ = _
    rw [← Ver.wordHom_comp, hιρ, Ver.wordHom_eq_wordEnd]
    exact map_one (Ver.wordEnd q n m)
  refine ⟨⟨P.incl (n + m) (Alc.addCol μ) s' ≫ R ≫ P.proj m μ s,
    P.incl m μ s ≫ I ≫ P.proj (n + m) (Alc.addCol μ) s', ?_, ?_⟩⟩
  · calc _ = P.incl (n + m) (Alc.addCol μ) s' ≫ (R ≫ (P.proj m μ s ≫ P.incl m μ s) ≫ I) ≫
          P.proj (n + m) (Alc.addCol μ) s' := by simp only [Category.assoc]
      _ = 𝟙 _ := by
        rw [← e2]
        simp only [Category.assoc]
        rw [P.incl_proj_self, Category.comp_id, P.incl_proj_self]
  · calc _ = P.incl m μ s ≫ I ≫ (P.proj (n + m) (Alc.addCol μ) s' ≫
          P.incl (n + m) (Alc.addCol μ) s') ≫ R ≫ P.proj m μ s := by simp only [Category.assoc]
      _ = P.incl m μ s ≫ (I ≫ R) ≫ (P.proj m μ s ≫ P.incl m μ s) ≫ (I ≫ R) ≫
          P.proj m μ s := by rw [e2]; simp only [Category.assoc]
      _ = 𝟙 _ := by
        rw [e3]
        simp only [Category.id_comp, Category.assoc]
        rw [P.incl_proj_self, Category.comp_id, P.incl_proj_self]

/-- The object of every diagram is the object of a diagram with empty `n`-th row, with the same
differences of successive rows. -/
theorem Ver.exists_iso_reduced (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l)
    (hidem : ∀ m μ (s : PieriPath (Alc.edge n l) m μ),
      P.proj m μ s ≫ P.incl m μ s = Ver.wordEnd q n m (alcoveIdem q n l m μ s))
    (m : ℕ) (μ : Alc n l m) :
    ∃ (m' : ℕ) (κ : Alc n l m'), κ.1.1.rowLen (n - 1) = 0 ∧ κ.rowDiff = μ.rowDiff ∧
      Nonempty (P.T m μ ≅ P.T m' κ) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.eq_zero_or_pos (μ.1.1.rowLen (n - 1)) with h | h
    · exact ⟨m, μ, h, rfl, ⟨Iso.refl _⟩⟩
    · obtain ⟨m', κ, rfl, hκ⟩ := Alc.exists_addCol_eq (by omega) μ h
      obtain rfl : Alc.addCol κ = μ := Alc.ext hκ
      obtain ⟨m'', κ', h0, hd, ⟨e⟩⟩ := ih m' (by omega) κ
      obtain ⟨a⟩ := Ver.nonempty_iso_addCol hn hl hnl hidem m' κ
      exact ⟨m'', κ', h0, hd.trans (Alc.rowDiff_addCol κ).symm, ⟨a ≪≫ e⟩⟩

/-- Isomorphic objects of the system have diagrams with the same differences of successive
rows: their levels differ by a multiple of `n`, which columns make up. -/
theorem Ver.rowDiff_eq_of_iso (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l)
    (hP : P.IsCyclicType n (Alc.colLabel n l hnl le_rfl))
    (hidem : ∀ m μ (s : PieriPath (Alc.edge n l) m μ),
      P.proj m μ s ≫ P.incl m μ s = Ver.wordEnd q n m (alcoveIdem q n l m μ s))
    {m m' : ℕ} {μ : Alc n l m} {μ' : Alc n l m'} (e : P.T m μ ≅ P.T m' μ') :
    μ.rowDiff = μ'.rowDiff := by
  have key : ∀ (d m m' : ℕ) (μ : Alc n l m) (μ' : Alc n l m'), m' = m + n * d →
      (P.T m μ ≅ P.T m' μ') → μ.rowDiff = μ'.rowDiff := by
    intro d
    induction d with
    | zero =>
      intro m m' μ μ' hm e
      obtain rfl : m' = m := by omega
      by_contra hne
      exact P.ne_zero _ μ (by
        rw [← e.hom_inv_id, P.hom_eq_zero (fun h => hne (congrArg Alc.rowDiff h)) e.hom,
          Limits.zero_comp])
    | succ d ih =>
      intro m m' μ μ' hm e
      rw [Nat.mul_succ] at hm
      obtain ⟨a⟩ := Ver.nonempty_iso_addCol hn hl hnl hidem m μ
      rw [← Alc.rowDiff_addCol μ]
      exact ih (n + m) m' _ μ' (by omega) (a ≪≫ e)
  have hne : e.hom ≠ 0 := fun h =>
    P.ne_zero m μ (by rw [← e.hom_inv_id, h, Limits.zero_comp])
  have hmod := hP.level m m' μ μ' e.hom hne
  rcases le_total m m' with hle | hle
  · obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' hle).1 hmod
    exact key d m m' μ μ' (by omega) e
  · obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' hle).1 hmod.symm
    exact (key d m' m μ' μ (by omega) e.symm).symm

/-- Two objects of the system are isomorphic exactly when the diagrams have the same
differences of successive rows, that is, differ by full columns. -/
theorem Ver.nonempty_iso_iff_rowDiff_eq (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l)
    (hP : P.IsCyclicType n (Alc.colLabel n l hnl le_rfl))
    (hidem : ∀ m μ (s : PieriPath (Alc.edge n l) m μ),
      P.proj m μ s ≫ P.incl m μ s = Ver.wordEnd q n m (alcoveIdem q n l m μ s))
    {m m' : ℕ} {μ : Alc n l m} {μ' : Alc n l m'} :
    Nonempty (P.T m μ ≅ P.T m' μ') ↔ μ.rowDiff = μ'.rowDiff := by
  refine ⟨fun ⟨e⟩ => Ver.rowDiff_eq_of_iso hn hl hnl hP hidem e, fun h => ?_⟩
  obtain ⟨j, κ, h0, hd, ⟨a⟩⟩ := Ver.exists_iso_reduced hn hl hnl hidem m μ
  obtain ⟨j', κ', h0', hd', ⟨a'⟩⟩ := Ver.exists_iso_reduced hn hl hnl hidem m' μ'
  have hval := Alc.eq_of_rowDiff_eq (by omega) κ κ' (hd.trans (h.trans hd'.symm)) h0 h0'
  obtain rfl : j = j' := by rw [← κ.1.2.1, ← κ'.1.2.1, hval]
  obtain rfl : κ = κ' := Alc.ext hval
  exact ⟨a ≪≫ a'.symm⟩

/-- Diagrams with fewer than `n` rows and isomorphic objects are equal. -/
theorem Ver.eq_of_iso_reduced (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l)
    (hP : P.IsCyclicType n (Alc.colLabel n l hnl le_rfl))
    (hidem : ∀ m μ (s : PieriPath (Alc.edge n l) m μ),
      P.proj m μ s ≫ P.incl m μ s = Ver.wordEnd q n m (alcoveIdem q n l m μ s))
    {μ ν : YoungDiagram} (h₁ : μ.colLen 0 < n) (h₂ : μ.rowLen 0 ≤ l - n)
    (h₁' : ν.colLen 0 < n) (h₂' : ν.rowLen 0 ≤ l - n)
    (e : P.T _ (Alc.ofReduced μ h₁ h₂) ≅ P.T _ (Alc.ofReduced ν h₁' h₂')) : μ = ν := by
  have h0 : ∀ {κ : YoungDiagram}, κ.colLen 0 < n → κ.rowLen (n - 1) = 0 := fun {κ} hκ => by
    by_contra h
    have h1 : (n - 1, 0) ∈ κ := YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h)
    rw [YoungDiagram.mem_iff_lt_colLen] at h1
    omega
  exact Alc.eq_of_rowDiff_eq (by omega) _ _ (Ver.rowDiff_eq_of_iso hn hl hnl hP hidem e)
    (h0 h₁) (h0 h₁')

/-- Every simple object of the Verlinde category is the object of a diagram with fewer than `n`
rows and at most `l - n` columns. -/
theorem Ver.exists_reduced_of_simple (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l)
    (hP : P.IsCyclicType n (Alc.colLabel n l hnl le_rfl))
    (hidem : ∀ m μ (s : PieriPath (Alc.edge n l) m μ),
      P.proj m μ s ≫ P.incl m μ s = Ver.wordEnd q n m (alcoveIdem q n l m μ s))
    (X : (Ver q n).1) (hX : Simple X) :
    ∃ (μ : YoungDiagram) (h₁ : μ.colLen 0 < n) (h₂ : μ.rowLen 0 ≤ l - n),
      Nonempty (X ≅ P.T _ (Alc.ofReduced μ h₁ h₂)) := by
  obtain ⟨m, ν, ⟨a⟩⟩ := hP.exhaust X hX
  obtain ⟨j, κ, h0, -, ⟨b⟩⟩ := Ver.exists_iso_reduced hn hl hnl hidem m ν
  have h₂ : κ.1.1.rowLen 0 ≤ l - n := by
    have := κ.2
    omega
  have hiso : ∀ (k : ℕ) (x : Alc n l k), k = j → x.1.1 = κ.1.1 →
      Nonempty (P.T j κ ≅ P.T k x) := by
    rintro _ x rfl h
    exact ⟨eqToIso (congrArg _ (Alc.ext h.symm))⟩
  obtain ⟨c⟩ := hiso _ (Alc.ofReduced κ.1.1 (κ.colLen_lt_of_rowLen_eq_zero (by omega) h0) h₂)
    κ.1.2.1 rfl
  exact ⟨κ.1.1, κ.colLen_lt_of_rowLen_eq_zero (by omega) h0, h₂, ⟨a ≪≫ b ≪≫ c⟩⟩

end Pieri

end VerlindeSL
