/-
The four-term relations of linear chord diagrams and of chord diagrams on one strand agree.
-/
import Canon.Lemmas.StrandChord.FourTerm
import Canon.Lemmas.SharedLemmasB.LinearChords.Insert

/-!
# The two four-term relations agree

The four-term relations among linear chord diagrams (`LinearChordDiagram.Rel`) are those among
the chord diagrams on one strand (`StrandChord.FourTermRel`), and the two algebras are opposite to
each other.

* `fourTermRel_iff`: the relations agree.
* `exists_algEquiv`: the algebra of linear chord diagrams is the opposite of the algebra of chord
  diagrams on one strand.
-/

namespace SharedLemmasB

namespace LinearChords

open StrandChord StrandChord.Diagram

variable {E F : LinearChordDiagram} {r K : ℕ}

/-- A linear chord diagram whose partners are carried along by a renumbering is drawn at the heights
that are carried along. -/
theorem toStrand_eq_of_conj {D D' : LinearChordDiagram} (hd : D'.degree = D.degree)
    {σ τ g : ℕ → ℕ} (h : ∀ i, D'.pair i = σ (D.pair (τ i)))
    (hσ : ∀ i < 2 * D.degree, σ i < 2 * D.degree ∧ τ (σ i) = i)
    (hτ : ∀ i < 2 * D.degree, τ i < 2 * D.degree)
    (hg : ∀ i < 2 * D.degree, ∀ j < 2 * D.degree, i < j → g (τ i) < g (τ j)) :
    toStrand D' = ofRaw (drawn D g) := by
  rw [← ofRaw_drawn (E := D') (θ := g ∘ τ) fun i hi j hj hij => hg i (hd ▸ hi) j (hd ▸ hj) hij]
  congr 1
  ext c
  simp only [drawn, Finset.mem_image, Finset.mem_range, hd, Function.comp_apply]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨τ i, hτ i hi, by rw [h, (hσ _ (pair_lt (hτ i hi))).2]⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨σ i, (hσ i hi).1, ?_⟩
    rw [h, (hσ i hi).2, (hσ _ (pair_lt hi)).2]

/-- The heights of the end points when the end point `e` of a chord is moved to the height `K` and
the other end point `f` of this chord to the height `4 f`. -/
def height (e f K i : ℕ) : ℕ := if i = e then K else if i = f then 4 * f else 4 * i + 2

/-- The heights keep the order when the end point before `a` is moved just below `a`. -/
theorem height_lt {a f i j : ℕ} (ha : 0 < a) (hf : f ≠ a) (hij : i < j) :
    height (a - 1) f (4 * a + 1) i < height (a - 1) f (4 * a + 1) j := by
  unfold height
  split_ifs <;> omega

/-- The heights keep the order when the end point before `a` is moved just above `a`. -/
theorem height_swap_lt {a f i j : ℕ} (ha : 0 < a) (hij : i < j) :
    height (a - 1) f (4 * a + 3) (Equiv.swap (a - 1) a i) <
      height (a - 1) f (4 * a + 3) (Equiv.swap (a - 1) a j) := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  unfold height
  split_ifs <;> omega

/-- The heights keep the order when the end point before `a` is moved just below `b`. -/
theorem height_shift_lt {a b f i j : ℕ} (ha : 0 < a) (hab : a < b) (hf : f ≠ b) (hij : i < j)
    {τ : ℕ → ℕ}
    (hτ : ∀ i, τ i = if i = b - 1 then a - 1 else if a - 1 ≤ i ∧ i < b - 1 then i + 1 else i) :
    height (a - 1) f (4 * b + 1) (τ i) < height (a - 1) f (4 * b + 1) (τ j) := by
  rw [hτ, hτ]
  unfold height
  split_ifs <;> omega

/-- The heights keep the order when the end point before `a` is moved just above `b`. -/
theorem height_shift_swap_lt {a b f i j : ℕ} (ha : 0 < a) (hab : a < b) (hij : i < j)
    {τ : ℕ → ℕ}
    (hτ : ∀ i, τ i = if i = b - 1 then a - 1 else if a - 1 ≤ i ∧ i < b - 1 then i + 1 else i) :
    height (a - 1) f (4 * b + 3) (τ (Equiv.swap (b - 1) b i)) <
      height (a - 1) f (4 * b + 3) (τ (Equiv.swap (b - 1) b j)) := by
  have h : ∀ i, τ (Equiv.swap (b - 1) b i) =
      if i = b then a - 1 else if a - 1 ≤ i ∧ i < b then i + 1 else i := fun i => by
    rw [hτ, Equiv.swap_apply_def]
    split_ifs <;> omega
  rw [h, h]
  unfold height
  split_ifs <;> omega

/-- Moving one chord leaves the others where they are. -/
theorem drawn_height {D : LinearChordDiagram} {e K : ℕ} (he : e < 2 * D.degree) :
    drawn D (height e (D.pair e) K) = insert s((0, 4 * D.pair e), (0, K))
      (((Finset.range (2 * D.degree)).filter fun i => i ≠ e ∧ i ≠ D.pair e).image fun i =>
        s((0, 4 * i + 2), (0, 4 * D.pair i + 2))) := by
  have hne : D.pair e ≠ e := fun h => by
    have := (D.pair_eq_self e).1 h
    omega
  have h1 : height e (D.pair e) K e = K := if_pos rfl
  have h2 : height e (D.pair e) K (D.pair e) = 4 * D.pair e := by
    rw [height, if_neg hne, if_pos rfl]
  have h3 : ∀ i, i ≠ e → i ≠ D.pair e → height e (D.pair e) K i = 4 * i + 2 := fun i hi hi' => by
    rw [height, if_neg hi, if_neg hi']
  have h4 : ∀ i, i ≠ e → i ≠ D.pair e → D.pair i ≠ e ∧ D.pair i ≠ D.pair e := fun i hi hi' =>
    ⟨fun h => hi' (by rw [← h, D.pair_pair]), fun h => hi (by rw [← D.pair_pair i, h, D.pair_pair])⟩
  ext c
  simp only [drawn, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases hi1 : i = e
    · left
      rw [hi1, h1, h2, Sym2.eq_swap]
    · by_cases hi2 : i = D.pair e
      · left
        rw [hi2, D.pair_pair, h1, h2]
      · right
        exact ⟨i, ⟨hi, hi1, hi2⟩, by rw [h3 i hi1 hi2, h3 _ (h4 i hi1 hi2).1 (h4 i hi1 hi2).2]⟩
  · rintro (rfl | ⟨i, ⟨hi, hi1, hi2⟩, rfl⟩)
    · exact ⟨e, he, by rw [h1, h2, Sym2.eq_swap]⟩
    · exact ⟨i, hi, by rw [h3 i hi1 hi2, h3 _ (h4 i hi1 hi2).1 (h4 i hi1 hi2).2]⟩

/-- Adding a chord to the diagram on one strand. -/
theorem addChord_toStrand (E : LinearChordDiagram) (r K : ℕ) :
    (toStrand E).addChord (0, 4 * r) (0, K) = ofRaw (inserted E r K) := by
  unfold addChord inserted
  rw [chords_toStrand]
  congr 2
  simp only [drawn, Finset.image_image]
  rfl

/-- A new end point above all end points may lie anywhere there. -/
theorem ofRaw_inserted_top {K r : ℕ} (hr : 2 * E.degree ≤ r) (hK : K % 4 = 1 ∨ K % 4 = 3)
    (hK' : K < 8 * E.degree) :
    ofRaw (inserted E r K) = ofRaw (inserted E (2 * E.degree) K) := by
  have h : inserted E (2 * E.degree) K =
      (inserted E r K).image (Sym2.map fun x => (x.1, min x.2 (8 * E.degree))) := by
    unfold inserted
    rw [Finset.image_insert, Sym2.map_mk, min_eq_right (by omega), min_eq_left (by omega),
      show 4 * (2 * E.degree) = 8 * E.degree by omega, Raw.image_map_eq_self]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_points_drawn.mp hx
    exact Prod.ext rfl (min_eq_left (by omega))
  rw [h]
  refine (ofRaw_image (φ := fun x => (x.1, min x.2 (8 * E.degree))) (isValid_inserted hK)
    (fun _ _ => rfl) ?_).symm
  intro x hx y hy _ hxy
  rw [mem_points_inserted] at hx hy
  show min x.2 _ < min y.2 _
  rcases hx with hx | hx | ⟨i, hi, hx⟩ <;> rcases hy with hy | hy | ⟨j, hj, hy⟩ <;>
    rw [hx, hy] at hxy ⊢ <;> omega

/-- Adding a chord next to an end point gives a linear chord diagram with a chord inserted. -/
theorem exists_toStrand_eq (E : LinearChordDiagram) (r : ℕ) {K : ℕ} (hK : K % 4 = 1 ∨ K % 4 = 3)
    (hK' : K < 8 * E.degree) : ∃ F, toStrand F = (toStrand E).addChord (0, 4 * r) (0, K) ∧
      toStrand F = ofRaw (inserted E (min r (2 * E.degree)) K) := by
  obtain ⟨F, hF⟩ := toStrand_surjective ((toStrand E).addChord (0, 4 * r) (0, K))
  refine ⟨F, hF, ?_⟩
  rw [hF, addChord_toStrand]
  rcases le_total r (2 * E.degree) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, ofRaw_inserted_top h hK hK']

/-- The four diagrams of a four-term relation on one strand are a four-term quadruple of linear
chord diagrams. -/
theorem exists_isFourTerm {D : Diagram (Fin 1)} {p q r : Fin 1 × ℕ} (hpq : s(p, q) ∈ D.chords)
    (hlt : p.2 < q.2) : ∃ D₁ D₂ D₃ D₄, LinearChordDiagram.IsFourTerm D₁ D₂ D₃ D₄ ∧
      toStrand D₁ = D.fourTerm p q r 0 ∧ toStrand D₂ = D.fourTerm p q r 1 ∧
      toStrand D₃ = D.fourTerm p q r 2 ∧ toStrand D₄ = D.fourTerm p q r 3 := by
  obtain ⟨E, rfl⟩ := toStrand_surjective D
  obtain ⟨s, p⟩ := p
  obtain ⟨t, q⟩ := q
  obtain ⟨u, r⟩ := r
  obtain rfl : s = 0 := Subsingleton.elim _ _
  obtain rfl : t = 0 := Subsingleton.elim _ _
  obtain rfl : u = 0 := Subsingleton.elim _ _
  rw [chords_toStrand] at hpq
  obtain ⟨hp, hpq⟩ := mem_drawn_iff.mp hpq
  have hq : q < 2 * E.degree := hpq ▸ pair_lt hp
  obtain ⟨D₁, h1, k1⟩ := exists_toStrand_eq E r (K := 4 * p + 1) (by omega) (by omega)
  obtain ⟨D₂, h2, k2⟩ := exists_toStrand_eq E r (K := 4 * p + 3) (by omega) (by omega)
  obtain ⟨D₃, h3, k3⟩ := exists_toStrand_eq E r (K := 4 * q + 1) (by omega) (by omega)
  obtain ⟨D₄, h4, k4⟩ := exists_toStrand_eq E r (K := 4 * q + 3) (by omega) (by omega)
  exact ⟨D₁, D₂, D₃, D₄, isFourTerm_of_inserted hlt hq hpq (min_le_right _ _) k1 k2 k3 k4,
    h1, h2, h3, h4⟩

/-- A four-term quadruple of linear chord diagrams consists of the four diagrams of a four-term
relation on one strand. -/
theorem exists_fourTerm {D₁ D₂ D₃ D₄ : LinearChordDiagram}
    (h : LinearChordDiagram.IsFourTerm D₁ D₂ D₃ D₄) :
    ∃ (D : Diagram (Fin 1)) (p q r : Fin 1 × ℕ), s(p, q) ∈ D.chords ∧
      toStrand D₁ = D.fourTerm p q r 0 ∧ toStrand D₂ = D.fourTerm p q r 1 ∧
      toStrand D₃ = D.fourTerm p q r 2 ∧ toStrand D₄ = D.fourTerm p q r 3 := by
  obtain ⟨d2, d3, d4, a, b, ha, hab, hpa, h2, h3, h4⟩ := h
  have hpb : D₁.pair b = a := by rw [← hpa, D₁.pair_pair]
  have han : a < 2 * D₁.degree := by
    by_contra hn
    have := (D₁.pair_eq_self a).2 (by omega)
    omega
  have hbn : b < 2 * D₁.degree := hpa ▸ pair_lt han
  set f := D₁.pair (a - 1) with hf
  have hfa : f ≠ a := fun h => by
    have : D₁.pair f = a - 1 := D₁.pair_pair _
    rw [h, hpa] at this
    omega
  have hfb : f ≠ b := fun h => by
    have : D₁.pair f = a - 1 := D₁.pair_pair _
    rw [h, hpb] at this
    omega
  obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℕ, ∀ j, σ j = if j = a - 1 then b - 1 else
      if a ≤ j ∧ j < b then j - 1 else j := ⟨_, fun _ => rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℕ, ∀ i, τ i = if i = b - 1 then a - 1 else
      if a - 1 ≤ i ∧ i < b - 1 then i + 1 else i := ⟨_, fun _ => rfl⟩
  have h3' : ∀ i, D₃.pair i = σ (D₁.pair (τ i)) := fun i => by rw [h3, hσ, hτ]
  have hswap : ∀ {c n : ℕ}, c < n → ∀ i < n, Equiv.swap (c - 1) c i < n := fun hc i hi => by
    rw [Equiv.swap_apply_def]
    split_ifs <;> omega
  have hσn : ∀ i < 2 * D₁.degree, σ i < 2 * D₁.degree ∧ τ (σ i) = i := fun i hi => by
    rw [hτ, hσ]
    constructor <;> split_ifs <;> omega
  have hτn : ∀ i < 2 * D₁.degree, τ i < 2 * D₁.degree := fun i hi => by
    rw [hτ]
    split_ifs <;> omega
  have e1 : toStrand D₁ = ofRaw (drawn D₁ (height (a - 1) f (4 * a + 1))) :=
    (ofRaw_drawn fun i _ j _ hij => height_lt ha hfa hij).symm
  have e2 : toStrand D₂ = ofRaw (drawn D₁ (height (a - 1) f (4 * a + 3))) :=
    toStrand_eq_of_conj d2 h2 (fun i hi => ⟨hswap han i hi, Equiv.swap_apply_self _ _ _⟩)
      (hswap han) fun i _ j _ hij => height_swap_lt ha hij
  have e3 : toStrand D₃ = ofRaw (drawn D₁ (height (a - 1) f (4 * b + 1))) :=
    toStrand_eq_of_conj d3 h3' hσn hτn fun i _ j _ hij => height_shift_lt ha hab hfb hij hτ
  have e4 : toStrand D₄ = ofRaw (drawn D₁ (height (a - 1) f (4 * b + 3))) :=
    toStrand_eq_of_conj (σ := fun j => Equiv.swap (b - 1) b (σ j))
      (τ := fun i => τ (Equiv.swap (b - 1) b i)) d4 (fun i => by rw [h4, h3'])
      (fun i hi => ⟨hswap hbn _ (hσn i hi).1, by rw [Equiv.swap_apply_self, (hσn i hi).2]⟩)
      (fun i hi => hτn _ (hswap hbn i hi)) fun i _ j _ hij => height_shift_swap_lt ha hab hij hτ
  have he : a - 1 < 2 * D₁.degree := by omega
  rw [drawn_height he] at e1 e2 e3 e4
  set S := ((Finset.range (2 * D₁.degree)).filter fun i => i ≠ a - 1 ∧ i ≠ D₁.pair (a - 1)).image
    fun i => s(((0 : Fin 1), 4 * i + 2), ((0 : Fin 1), 4 * D₁.pair i + 2)) with hS
  have hsub : S ⊆ drawn D₁ fun i => 4 * i + 2 :=
    Finset.image_subset_image (Finset.filter_subset _ _)
  have hval : Raw.IsValid S := by
    have := isValid_drawn (E := D₁) (θ := fun i => 4 * i + 2) fun i _ j _ h => by simpa using h
    exact ⟨fun c hc => this.1 c (hsub hc), fun c hc c' hc' => this.2 c (hsub hc) c' (hsub hc')⟩
  have hmod : ∀ z ∈ Raw.points S, z.2 % 4 = 2 := fun z hz => by
    obtain ⟨c, hc, hzc⟩ := Raw.mem_points.mp hz
    obtain ⟨i, -, rfl⟩ := mem_points_drawn.mp (Raw.mem_points.mpr ⟨c, hsub hc, hzc⟩)
    show (4 * i + 2) % 4 = 2
    omega
  have hS' : s(((0 : Fin 1), 4 * a + 2), ((0 : Fin 1), 4 * b + 2)) ∈ S :=
    Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr han, by omega,
      hfa.symm⟩, by rw [hpa]⟩
  have hSa : ((0 : Fin 1), 4 * a + 2) ∈ Raw.points S :=
    Raw.mem_points.mpr ⟨_, hS', Sym2.mem_mk_left _ _⟩
  have hSb : ((0 : Fin 1), 4 * b + 2) ∈ Raw.points S :=
    Raw.mem_points.mpr ⟨_, hS', Sym2.mem_mk_right _ _⟩
  refine ⟨ofRaw S, Raw.rank (Raw.points S) (0, 4 * a + 2), Raw.rank (Raw.points S) (0, 4 * b + 2),
    Raw.rank (Raw.points S) (0, 4 * f), ?_, ?_, ?_, ?_, ?_⟩
  · rw [chords_ofRaw_of_isValid hval]
    exact Finset.mem_image.mpr ⟨_, hS', rfl⟩
  · rw [e1, ofRaw_insert_eq_addChord hval hmod 0 0 (by omega) hSa (.inl rfl)]
    rw [show (4 * a + 1) % 4 = 1 by omega]
    rfl
  · rw [e2, ofRaw_insert_eq_addChord hval hmod 0 0 (by omega) hSa (.inr rfl)]
    rw [show (4 * a + 3) % 4 = 3 by omega]
    rfl
  · rw [e3, ofRaw_insert_eq_addChord hval hmod 0 0 (by omega) hSb (.inl rfl)]
    rw [show (4 * b + 1) % 4 = 1 by omega]
    rfl
  · rw [e4, ofRaw_insert_eq_addChord hval hmod 0 0 (by omega) hSb (.inr rfl)]
    rw [show (4 * b + 3) % 4 = 3 by omega]
    rfl

section Algebra

open MulOpposite

variable (R : Type*) [CommRing R]

/-- The two four-term relations agree: a four-term relation among the chord diagrams on one strand
is one among the linear chord diagrams. -/
theorem fourTermRel_iff (x y : MonoidAlgebra R (Diagram (Fin 1))) :
    FourTermRel R (Fin 1) x y ↔
      ∃ D₁ D₂ D₃ D₄, LinearChordDiagram.IsFourTerm D₁ D₂ D₃ D₄ ∧
        x = .of R _ (toStrand D₁) + .of R _ (toStrand D₃) ∧
        y = .of R _ (toStrand D₂) + .of R _ (toStrand D₄) := by
  constructor
  · rintro ⟨D, p, q, r, hpq, rfl, rfl⟩
    rcases lt_trichotomy p.2 q.2 with hlt | heq | hlt
    · obtain ⟨D₁, D₂, D₃, D₄, h, h1, h2, h3, h4⟩ := exists_isFourTerm (r := r) hpq hlt
      exact ⟨D₁, D₂, D₃, D₄, h, by rw [h1, h3], by rw [h2, h4]⟩
    · exact absurd (Sym2.mk_isDiag_iff.mpr (Prod.ext (Subsingleton.elim _ _) heq))
        (D.isValid_chords.1 _ hpq)
    · obtain ⟨D₁, D₂, D₃, D₄, h, h1, h2, h3, h4⟩ :=
        exists_isFourTerm (r := r) (Sym2.eq_swap ▸ hpq) hlt
      exact ⟨D₁, D₂, D₃, D₄, h, by rw [h1, h3, add_comm]; rfl, by rw [h2, h4, add_comm]; rfl⟩
  · rintro ⟨D₁, D₂, D₃, D₄, h, rfl, rfl⟩
    obtain ⟨D, p, q, r, hpq, h1, h2, h3, h4⟩ := exists_fourTerm h
    exact ⟨D, p, q, r, hpq, by rw [h1, h3], by rw [h2, h4]⟩

/-- The class of a linear chord diagram, read on one strand, in the opposite algebra. -/
noncomputable def toChordAlgebra :
    LinearChordDiagramAlgebra R →ₐ[R] (ChordAlgebra R (Fin 1))ᵐᵒᵖ :=
  RingQuot.liftAlgHom R ⟨MonoidAlgebra.lift R _ _
    { toFun := fun E => op (ChordAlgebra.of R (Fin 1) (toStrand E))
      map_one' := by rw [toStrand_one, map_one, op_one]
      map_mul' := fun D E => by rw [toStrand_mul, map_mul, op_mul] }, by
    intro x y h
    refine h.map_eq _ fun D₁ D₂ D₃ D₄ h4 => ?_
    obtain ⟨D, p, q, r, hpq, h1, h2, h3, h4⟩ := exists_fourTerm h4
    simp only [MonoidAlgebra.lift_of, MonoidHom.coe_mk, OneHom.coe_mk, h1, h2, h3, h4, ← op_add]
    rw [ChordAlgebra.of_fourTerm R hpq r]⟩

/-- The value on the class of a diagram. -/
theorem toChordAlgebra_of (E : LinearChordDiagram) :
    toChordAlgebra R (RingQuot.mkAlgHom R (LinearChordDiagram.Rel R) (.of R _ E)) =
      op (ChordAlgebra.of R (Fin 1) (toStrand E)) := by
  rw [toChordAlgebra, RingQuot.liftAlgHom_mkAlgHom_apply, MonoidAlgebra.lift_of]
  rfl

/-- The class of a diagram on one strand, read as a linear chord diagram, in the opposite
algebra. -/
theorem exists_ofChordAlgebra : ∃ g : ChordAlgebra R (Fin 1) →ₐ[R] (LinearChordDiagramAlgebra R)ᵐᵒᵖ,
    ∀ E, g (ChordAlgebra.of R (Fin 1) (toStrand E)) =
      op (RingQuot.mkAlgHom R (LinearChordDiagram.Rel R) (.of R _ E)) := by
  choose f hf using toStrand_surjective
  have hf' : ∀ E, f (toStrand E) = E := fun E => toStrand_injective (hf _)
  let g : Diagram (Fin 1) →* (LinearChordDiagramAlgebra R)ᵐᵒᵖ :=
    { toFun := fun D => op (RingQuot.mkAlgHom R (LinearChordDiagram.Rel R) (.of R _ (f D)))
      map_one' := by rw [← toStrand_one, hf', map_one, map_one, op_one]
      map_mul' := fun D E => by
        rw [← op_mul, ← map_mul, ← map_mul, show f (D * E) = f E * f D from toStrand_injective
          (by rw [hf, toStrand_mul, hf, hf])] }
  have hg : ∀ E, g (toStrand E) =
      op (RingQuot.mkAlgHom R (LinearChordDiagram.Rel R) (.of R _ E)) := fun E => by
    show op (RingQuot.mkAlgHom R _ (MonoidAlgebra.of R _ (f (toStrand E)))) = _
    rw [hf']
  refine ⟨ChordAlgebra.lift R (Fin 1) g fun x y h => ?_, fun E => ?_⟩
  · obtain ⟨D₁, D₂, D₃, D₄, h4, rfl, rfl⟩ := (fourTermRel_iff R x y).1 h
    rw [map_add, map_add, MonoidAlgebra.lift_of, MonoidAlgebra.lift_of, MonoidAlgebra.lift_of,
      MonoidAlgebra.lift_of, hg, hg, hg, hg, ← op_add, ← op_add,
      ← map_add (RingQuot.mkAlgHom R (LinearChordDiagram.Rel R)),
      ← map_add (RingQuot.mkAlgHom R (LinearChordDiagram.Rel R)),
      ← RingQuot.mkAlgHom_rel R (.fourTerm h4)]
  · rw [ChordAlgebra.lift_of, hg]

/-- The algebra of linear chord diagrams is the opposite of the algebra of chord diagrams on one
strand: the product of the first puts the second factor behind the first one on the line, that of
the second puts the first factor on top. -/
theorem exists_algEquiv : ∃ e : LinearChordDiagramAlgebra R ≃ₐ[R] (ChordAlgebra R (Fin 1))ᵐᵒᵖ,
    ∀ E, e (RingQuot.mkAlgHom R (LinearChordDiagram.Rel R) (.of R _ E)) =
      op (ChordAlgebra.of R (Fin 1) (toStrand E)) := by
  obtain ⟨g, hg⟩ := exists_ofChordAlgebra R
  refine ⟨AlgEquiv.ofAlgHom (toChordAlgebra R) (AlgHom.opComm g) ?_ ?_, toChordAlgebra_of R⟩
  · refine AlgHom.opComm.symm.injective (ChordAlgebra.algHom_ext R fun D => ?_)
    obtain ⟨E, rfl⟩ := toStrand_surjective D
    show op (toChordAlgebra R (unop (g (ChordAlgebra.of R (Fin 1) (toStrand E))))) = op (op _)
    rw [hg, unop_op, toChordAlgebra_of]
  · apply RingQuot.ringQuot_ext'
    apply (MonoidAlgebra.lift R _ _).symm.injective
    refine MonoidHom.ext fun E => ?_
    show unop (g (unop (toChordAlgebra R (RingQuot.mkAlgHom R _ (MonoidAlgebra.of R _ E))))) =
      RingQuot.mkAlgHom R _ (MonoidAlgebra.of R _ E)
    rw [toChordAlgebra_of, unop_op, hg, unop_op]

end Algebra

end LinearChords

end SharedLemmasB
