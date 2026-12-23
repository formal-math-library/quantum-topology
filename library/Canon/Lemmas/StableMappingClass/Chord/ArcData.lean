/-
The arcs and ends of arcs of a chord surface.
-/
import Canon.Lemmas.StableMappingClass.Chord.RegionSurface
import Canon.Lemmas.StableMappingClass.Connectivity.Model
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Prod.Lex

/-!
# Arcs of a chord surface

An arc is the orbit of a chord that is essential and crosses none of its translates.  An end of an
arc is the orbit of a directed such chord, written as the chosen representative `x` of the orbit
of its origin and the other end `y`; the ends at one point are ordered by the cyclic order cut open
at `x`.

## Main definitions

* `StableMappingClass.Chord.arcData`: the `ArcData` of a chord surface.
* `StableMappingClass.Chord.chordsOf`: the chords of a finite set of arcs.
-/

namespace StableMappingClass.Chord

universe u v

variable {π : Type v} {P : Type u} [Group π] [MulAction π P] [LinearOrder P]
variable (H : Subgroup π) (Q : Set P)

omit [LinearOrder P] in
/-- Two points of `Q` are related when an element of `H` maps one to the other. -/
def orbitSetoid : Setoid Q where
  r a b := ∃ g ∈ H, g • (a : P) = b
  iseqv :=
    ⟨fun a => ⟨1, H.one_mem, one_smul _ _⟩,
      fun {a b} ⟨g, hg, h⟩ => ⟨g⁻¹, H.inv_mem hg, by rw [← h, inv_smul_smul]⟩,
      fun {a b c} ⟨g, hg, h⟩ ⟨k, hk, h'⟩ => ⟨k * g, H.mul_mem hk hg, by rw [mul_smul, h, h']⟩⟩

/-- The orbits of marked points. -/
abbrev Pt : Type u := Quotient (orbitSetoid H Q)

variable {H Q}

/-- The chosen point of an orbit. -/
noncomputable def base (o : Pt H Q) : P := (Quotient.out o : Q)

omit [LinearOrder P] in
/-- The chosen point of an orbit is a point of the surface. -/
theorem base_mem (o : Pt H Q) : base o ∈ Q := (Quotient.out o).2

omit [LinearOrder P] in
/-- Chosen points of one orbit are equal. -/
theorem eq_of_smul_base {o o' : Pt H Q} {g : π} (hg : g ∈ H) (h : g • base o = base o') :
    o = o' := by
  rw [← Quotient.out_eq o, ← Quotient.out_eq o']
  exact Quotient.sound ⟨g, hg, h⟩

omit [LinearOrder P] in
/-- Every point is a translate of a chosen one. -/
theorem exists_smul_base {x : P} (hx : x ∈ Q) : ∃ o : Pt H Q, ∃ g ∈ H, g • base o = x := by
  refine ⟨Quotient.mk (orbitSetoid H Q) ⟨x, hx⟩, ?_⟩
  exact Quotient.mk_out (s := orbitSetoid H Q) (⟨x, hx⟩ : Q)

omit [LinearOrder P] in
/-- Finitely many orbits of points. -/
theorem finite_pt (hF : ∃ F : Finset P, ∀ x ∈ Q, ∃ g ∈ H, ∃ y ∈ F, g • y = x) :
    Finite (Pt H Q) := by
  obtain ⟨F, hF⟩ := hF
  choose g hg y hy hgy using fun o : Pt H Q => hF (base o) (base_mem o)
  refine Finite.of_injective (fun o => (⟨y o, hy o⟩ : F)) fun o o' h => ?_
  have h' : y o = y o' := congrArg Subtype.val h
  refine eq_of_smul_base (H.mul_mem (hg o') (H.inv_mem (hg o))) ?_
  rw [mul_smul, ← hgy o, inv_smul_smul, h', hgy o']

variable (H Q) in
/-- The chord is essential, has two different ends in `Q` and crosses none of its translates. -/
def IsArcChord (c : Sym2 P) : Prop :=
  IsEssential Q c ∧ (∀ x ∈ c, x ∈ Q) ∧ ¬c.IsDiag ∧ ∀ g ∈ H, ¬Crosses (translate g c) c

/-- Translates of arc chords are arc chords. -/
theorem IsArcChord.translate (hA : IsActing H Q) {c : Sym2 P} (h : IsArcChord H Q c) {g : π}
    (hg : g ∈ H) : IsArcChord H Q (translate g c) := by
  induction c using Sym2.ind with
  | h a b =>
    have ha : a ∈ Q := h.2.1 a (Sym2.mem_mk_left a b)
    have hb : b ∈ Q := h.2.1 b (Sym2.mem_mk_right a b)
    refine ⟨fun x y hxy => ?_, ?_, ?_, fun k hk => ?_⟩
    · rw [translate_mk] at hxy
      rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨z, hz, hzz⟩ := h.1 a b rfl
        exact ⟨g • z, hA.smul_mem g hg z hz, hA.between_smul g hg a ha z hz b hb hzz⟩
      · obtain ⟨z, hz, hzz⟩ := h.1 b a Sym2.eq_swap
        exact ⟨g • z, hA.smul_mem g hg z hz, hA.between_smul g hg b hb z hz a ha hzz⟩
    · intro x hx
      rw [translate_mk] at hx
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      exacts [hA.smul_mem g hg a ha, hA.smul_mem g hg b hb]
    · simpa [smul_left_cancel_iff] using h.2.2.1
    · intro hcr
      have hgi := H.inv_mem hg
      refine h.2.2.2 (g⁻¹ * k * g) (H.mul_mem (H.mul_mem hgi hk) hg) ?_
      rw [translate_mk, translate_mk] at hcr
      have := (hA.crosses_translate_iff hgi (hA.smul_mem k hk _ (hA.smul_mem g hg a ha))
        (hA.smul_mem k hk _ (hA.smul_mem g hg b hb)) (hA.smul_mem g hg a ha)
        (hA.smul_mem g hg b hb)).mpr hcr
      simpa [mul_smul] using this

variable (H Q) in
/-- Ends of arcs: an orbit of points and the other end of the chord at its chosen point. -/
abbrev Dart : Type u := {d : Pt H Q × P // IsArcChord H Q s(base d.1, d.2)}

/-- The chord of an end at its chosen point. -/
noncomputable def dartChord (d : Dart H Q) : Sym2 P := s(base d.1.1, d.1.2)

/-- The orbit of the chord of an end. -/
def dartOrbit (d : Dart H Q) : Set (Sym2 P) :=
  {c | ∃ g ∈ H, translate g (dartChord d) = c}

variable (H Q) in
/-- Arcs: orbits of chords of ends. -/
def Arc : Type u := {A : Set (Sym2 P) // ∃ d : Dart H Q, dartOrbit d = A}

/-- The two ends of a chord of an end lie in `Q` and differ. -/
theorem Dart.mem (d : Dart H Q) : d.1.2 ∈ Q := d.2.2.1 _ (Sym2.mem_mk_right _ _)

/-- The other end of a chord of an end is not its chosen point. -/
theorem Dart.ne (d : Dart H Q) : base d.1.1 ≠ d.1.2 := by simpa using d.2.2.2.1

/-- Every directed arc chord is a translate of the chord of a unique end. -/
theorem exists_dart (hA : IsActing H Q) {x y : P} (h : IsArcChord H Q s(x, y)) :
    ∃ d : Dart H Q, ∃ g ∈ H, g • base d.1.1 = x ∧ g • d.1.2 = y := by
  obtain ⟨o, g, hg, hgx⟩ := exists_smul_base (H := H) (h.2.1 x (Sym2.mem_mk_left x y))
  have := h.translate hA (H.inv_mem hg)
  rw [translate_mk, ← hgx, inv_smul_smul] at this
  exact ⟨⟨(o, g⁻¹ • y), this⟩, g, hg, hgx, smul_inv_smul g y⟩

/-- Ends are determined by one translate of their directed chord. -/
theorem Dart.eq_of_smul (hA : IsActing H Q) {d e : Dart H Q} {g : π} (hg : g ∈ H)
    (h₁ : g • base d.1.1 = base e.1.1) (h₂ : g • d.1.2 = e.1.2) : d = e := by
  obtain rfl : g = 1 := by
    have ho := eq_of_smul_base hg h₁
    exact hA.eq_one_of_smul_eq g hg _ (base_mem d.1.1) (h₁.trans (by rw [ho]))
  rw [one_smul] at h₁ h₂
  exact Subtype.ext (Prod.ext (eq_of_smul_base H.one_mem (by rw [one_smul]; exact h₁)) h₂)

/-- The reversed directed chord is an arc chord. -/
theorem Dart.isArcChord_swap (d : Dart H Q) : IsArcChord H Q s(d.1.2, base d.1.1) :=
  Sym2.eq_swap ▸ d.2

/-- The other end of the arc of an end. -/
noncomputable def revDart (hA : IsActing H Q) (d : Dart H Q) : Dart H Q :=
  (exists_dart hA d.isArcChord_swap).choose

/-- The defining property of the other end. -/
theorem revDart_spec (hA : IsActing H Q) (d : Dart H Q) :
    ∃ g ∈ H, g • base (revDart hA d).1.1 = d.1.2 ∧ g • (revDart hA d).1.2 = base d.1.1 :=
  (exists_dart hA d.isArcChord_swap).choose_spec

/-- Reversing twice gives the end back. -/
theorem revDart_revDart (hA : IsActing H Q) (d : Dart H Q) : revDart hA (revDart hA d) = d := by
  obtain ⟨g, hg, hgx, hgy⟩ := revDart_spec hA d
  obtain ⟨k, hk, hkx, hky⟩ := revDart_spec hA (revDart hA d)
  refine Dart.eq_of_smul hA (H.mul_mem hg hk) ?_ ?_
  · rw [mul_smul, hkx, hgy]
  · rw [mul_smul, hky, hgx]

/-- An end differs from the other end of its arc. -/
theorem revDart_ne (hA : IsActing H Q) (d : Dart H Q) : revDart hA d ≠ d := by
  intro he
  obtain ⟨g, hg, hgx, hgy⟩ := revDart_spec hA d
  rw [he] at hgx hgy
  have hsq : g ^ 2 = 1 := hA.eq_one_of_smul_eq _ (H.pow_mem hg 2) _ (base_mem d.1.1)
    (by rw [pow_two, mul_smul, hgx, hgy])
  obtain rfl := hA.eq_one_of_pow_eq_one g hg 2 two_ne_zero hsq
  exact d.ne (by simpa using hgx)

/-- The orbit of an end contains its chord. -/
theorem dartChord_mem (d : Dart H Q) : dartChord d ∈ dartOrbit d :=
  ⟨1, H.one_mem, translate_one _⟩

/-- An orbit of chords through a translate is the orbit. -/
theorem dartOrbit_eq {d e : Dart H Q} {g : π} (hg : g ∈ H)
    (h : translate g (dartChord d) = dartChord e) : dartOrbit e = dartOrbit d := by
  ext c
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k * g, H.mul_mem hk hg, by rw [translate_mul, h]⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k * g⁻¹, H.mul_mem hk (H.inv_mem hg),
      by rw [translate_mul, ← h, translate_inv_translate]⟩

/-- The two ends of an arc have the same orbit. -/
theorem dartOrbit_revDart (hA : IsActing H Q) (d : Dart H Q) :
    dartOrbit (revDart hA d) = dartOrbit d := by
  obtain ⟨g, hg, hgx, hgy⟩ := revDart_spec hA d
  refine (dartOrbit_eq hg ?_).symm
  simp only [dartChord, translate_mk, hgx, hgy]
  exact Sym2.eq_swap

/-- An orbit of chords has two ends. -/
theorem eq_or_eq_revDart (hA : IsActing H Q) {d e : Dart H Q}
    (h : dartOrbit d = dartOrbit e) : e = d ∨ e = revDart hA d := by
  obtain ⟨g, hg, hge⟩ : dartChord e ∈ dartOrbit d := h ▸ dartChord_mem e
  simp only [dartChord, translate_mk, Sym2.eq_iff] at hge
  rcases hge with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl (Dart.eq_of_smul hA hg h₁ h₂).symm
  · obtain ⟨k, hk, hkx, hky⟩ := revDart_spec hA d
    refine Or.inr (Dart.eq_of_smul hA (H.mul_mem hg hk) ?_ ?_).symm
    · rw [mul_smul, hkx, h₂]
    · rw [mul_smul, hky, h₁]

/-- The position of `y` in the linear order cut open at `x`. -/
def cutKey (x y : P) : Bool ×ₗ P := toLex (decide (y < x), y)

/-- The cut order is the cyclic order seen from `x`. -/
theorem cutKey_lt_iff {x y z : P} (hy : y ≠ x) (hz : z ≠ x) :
    cutKey x y < cutKey x z ↔ Between x y z := by
  simp only [cutKey, Prod.Lex.toLex_lt_toLex]
  rcases lt_or_gt_of_ne hy with h₁ | h₁ <;> rcases lt_or_gt_of_ne hz with h₂ | h₂ <;>
    simp [h₁, h₂, h₁.not_gt, h₂.not_gt, Between]

/-- The key that orders the ends: first by their point, then cut open there. -/
noncomputable def dartKey (d : Dart H Q) : P ×ₗ (Bool ×ₗ P) :=
  toLex (base d.1.1, cutKey (base d.1.1) d.1.2)

omit [MulAction π P] in
/-- Auxiliary: a pair in the lexicographic product is determined by its entries. -/
private theorem toLex_pair_inj {α β : Type*} {a a' : α} {b b' : β}
    (h : toLex (a, b) = toLex (a', b')) : a = a' ∧ b = b' :=
  Prod.ext_iff.mp (toLex.injective h)

/-- The keys distinguish the ends. -/
theorem dartKey_injective : Function.Injective (dartKey : Dart H Q → P ×ₗ (Bool ×ₗ P)) := by
  intro d e h
  obtain ⟨h₁, h₂⟩ := toLex_pair_inj h
  exact Subtype.ext (Prod.ext (eq_of_smul_base H.one_mem (by rw [one_smul]; exact h₁))
    (toLex_pair_inj h₂).2)

/-- The arcs and ends of arcs of a chord surface. -/
noncomputable def arcData (hS : IsSurface H Q) : Connectivity.ArcData.{u} where
  Pt := Pt H Q
  Dart := Dart H Q
  Arc := Arc H Q
  fintypePt := @Fintype.ofFinite _ (finite_pt hS.finite_orbits)
  linearOrder := LinearOrder.lift' dartKey dartKey_injective
  origin d := d.1.1
  rev := revDart hS.toIsActing
  arc d := ⟨dartOrbit d, d, rfl⟩
  Compat a b := ∀ c ∈ a.1, ∀ e ∈ b.1, ¬Crosses c e
  rev_rev := revDart_revDart hS.toIsActing
  rev_ne := revDart_ne hS.toIsActing
  arc_rev d := Subtype.ext (dartOrbit_revDart hS.toIsActing d)
  eq_or_eq_rev _ _ h := eq_or_eq_revDart hS.toIsActing (congrArg Subtype.val h)
  arc_surjective := fun ⟨_, d, hd⟩ => ⟨d, Subtype.ext hd⟩
  compat_symm _ _ h c hc e he hce := h e he c hc (crosses_comm.mp hce)

/-- Ends at one point are ordered by the cyclic order seen from it. -/
theorem dart_lt_iff (hS : IsSurface H Q) {d e : (arcData hS).Dart}
    (h : (arcData hS).origin d = (arcData hS).origin e) :
    d < e ↔ Between (base d.1.1) d.1.2 e.1.2 := by
  change dartKey d < dartKey e ↔ _
  have h' : d.1.1 = e.1.1 := h
  simp only [dartKey, Prod.Lex.toLex_lt_toLex, h', lt_irrefl, false_or, true_and]
  exact cutKey_lt_iff (h' ▸ d.ne.symm) e.ne.symm

variable {hS : IsSurface H Q}

/-- The chords of a set of arcs. -/
def chordsOf (ρ : Finset (arcData hS).Arc) : Set (Sym2 P) :=
  {c | ∃ a ∈ ρ, c ∈ (a : Arc H Q).1}

/-- More arcs have more chords. -/
theorem chordsOf_mono {ρ ρ' : Finset (arcData hS).Arc} (h : ρ ⊆ ρ') :
    chordsOf ρ ⊆ chordsOf ρ' :=
  fun _ ⟨a, ha, hc⟩ => ⟨a, h ha, hc⟩

/-- Each chord of a set of arcs is an arc chord. -/
theorem isArcChord_of_mem_chordsOf (hA : IsActing H Q) {ρ : Finset (arcData hS).Arc} {c : Sym2 P}
    (hc : c ∈ chordsOf ρ) : IsArcChord H Q c := by
  obtain ⟨⟨A, d, rfl⟩, -, g, hg, rfl⟩ := hc
  exact d.2.translate hA hg

/-- The chord of an end lies in a set of arcs exactly when its arc does. -/
theorem dartChord_mem_chordsOf_iff {ρ : Finset (arcData hS).Arc} {d : (arcData hS).Dart} :
    dartChord d ∈ chordsOf ρ ↔ (arcData hS).arc d ∈ ρ := by
  refine ⟨?_, fun h => ⟨_, h, dartChord_mem d⟩⟩
  rintro ⟨⟨A, e, rfl⟩, ha, g, hg, hge⟩
  have : (arcData hS).arc d = (⟨dartOrbit e, e, rfl⟩ : Arc H Q) :=
    Subtype.ext (dartOrbit_eq hg hge)
  rw [this]
  exact ha

/-- A system of arcs gives a system of chords. -/
theorem isSystem_chordsOf (hS : IsSurface H Q) {ρ : Finset (arcData hS).Arc}
    (hρ : (arcData hS).IsSystem ρ) : IsSystem H Q (chordsOf ρ) where
  mem x y h := (isArcChord_of_mem_chordsOf hS.toIsActing h).2.1 x (Sym2.mem_mk_left x y)
  ne x y h := by simpa using (isArcChord_of_mem_chordsOf hS.toIsActing h).2.2.1
  not_crosses := by
    rintro c ⟨a, ha, hc⟩ e ⟨b, hb, he⟩
    by_cases hab : a = b
    · subst hab
      obtain ⟨A, d, rfl⟩ := a
      obtain ⟨g, hg, rfl⟩ := hc
      obtain ⟨k, hk, rfl⟩ := he
      intro hcr
      have hx := base_mem d.1.1
      have hy := d.mem
      simp only [dartChord, translate_mk] at hcr
      have hkg := H.mul_mem (H.inv_mem hk) hg
      refine d.2.2.2.2 _ hkg ?_
      rw [translate_mk, ← hS.crosses_translate_iff hk (hS.smul_mem _ hkg _ hx)
        (hS.smul_mem _ hkg _ hy) hx hy]
      simpa [mul_smul] using hcr
    · exact hρ a ha b hb hab c hc e he
  translate_mem := by
    rintro k hk c ⟨⟨A, d, rfl⟩, ha, g, hg, rfl⟩
    exact ⟨_, ha, k * g, H.mul_mem hk hg, translate_mul k g _⟩
  finite_orbits := by
    classical
    refine ⟨ρ.image fun a => dartChord a.2.choose, ?_⟩
    rintro c ⟨a, ha, hc⟩
    obtain ⟨g, hg, hgc⟩ : c ∈ dartOrbit a.2.choose := a.2.choose_spec.symm ▸ hc
    exact ⟨g, hg, _, Finset.mem_image_of_mem _ ha, hgc⟩

/-- The chords of arcs are essential. -/
theorem isEssentialSystem_chordsOf (hA : IsActing H Q) (ρ : Finset (arcData hS).Arc) :
    IsEssentialSystem Q (chordsOf ρ) :=
  fun _ hc => (isArcChord_of_mem_chordsOf hA hc).1

end StableMappingClass.Chord
