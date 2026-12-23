/-
Pentagons of data of simplices of the nerve of a closed class of bimodule categories.
-/
import Canon.Lemmas.TensorCat.GradedExtension.GlueData
import Canon.Lemmas.TensorCat.GradedExtension.Invertible
import Canon.Lemmas.TensorCat.GradedExtension.PentagonCocycle
import Canon.Lemmas.TensorCat.Picard.Nerve.Boundary
import Canon.Lemmas.TensorCat.Picard.Nerve.Classes

/-!
# Pentagons of data of simplices

The pentagon of five vertices fails by a scalar, these scalars satisfy the cocycle identity, and
rescaling the isomorphisms on quadruples with a repeated vertex makes every pentagon with a
repeated vertex hold.

* `TensorCat.BimodClass.PreSimplex.defect`: the scalar.
* `TensorCat.BimodClass.PreSimplex.defect_cocycle`: the cocycle identity.
* `TensorCat.BimodClass.PreSimplex.normalise`: the rescaled data, with
  `TensorCat.BimodClass.PreSimplex.defect_normalise_of_eq`.
* `TensorCat.BimodClass.PreSimplex.toSimplex`: data with no defect are a simplex.
-/

noncomputable section

namespace TensorCat.BimodClass

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open FinBimodCat

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
variable {S : BimodClass.{w, w, w + 1, t} k C}
variable {ι κ : Type} [LinearOrder ι] [LinearOrder κ]

namespace PreSimplex

/-- The pentagon on five vertices fails by `z`. -/
def PentagonAt (x : PreSimplex S ι) {i j l m n : ι} (p : i ≤ j)
    (q : j ≤ l) (r : l ≤ m) (s : m ≤ n) (z : kˣ) : Prop :=
  ∀ (a : (S.toBimod (x.edge i j p)).carrier)
    (b : (S.toBimod (x.edge j l q)).carrier)
    (c : (S.toBimod (x.edge l m r)).carrier)
    (d : (S.toBimod (x.edge m n s)).carrier),
    ((x.tetrahedron (p.trans q) r s).iso (((x.triangle p q).functor.functor.obj a).obj b) c d).hom ≫
        ((x.tetrahedron p q (r.trans s)).iso a b
          (((x.triangle r s).functor.functor.obj c).obj d)).hom =
      (z : k) • (((x.triangle ((p.trans q).trans r) s).functor.functor.map
          ((x.tetrahedron p q r).iso a b c).hom).app d ≫
        ((x.tetrahedron p (q.trans r) s).iso a
          (((x.triangle q r).functor.functor.obj b).obj c) d).hom ≫
          ((x.triangle p ((q.trans r).trans s)).functor.functor.obj a).map
            ((x.tetrahedron q r s).iso b c d).hom)

variable (x : PreSimplex S ι)

variable [Simple (𝟙_ C.carrier)]

theorem existsUnique_pentagonAt [IsAlgClosed k] {i j l m n : ι} (p : i ≤ j) (q : j ≤ l)
    (r : l ≤ m) (s : m ≤ n) : ∃! z, x.PentagonAt p q r s z := by
  have hX : (S.toBimod (x.edge i n (((p.trans q).trans r).trans s))).IsInvertible :=
    S.isInvertible _
  obtain ⟨z, hz⟩ := AssocIso.exists_pentagon_scalar hX (x.tetrahedron (p.trans q) r s)
    (x.tetrahedron p q (r.trans s)) (x.tetrahedron p q r) (x.tetrahedron p (q.trans r) s)
    (x.tetrahedron q r s)
  refine ⟨z, hz, fun z' hz' => ?_⟩
  obtain ⟨y, hy⟩ := hX.exists_not_isZero
  obtain ⟨u, d, π, hπ⟩ := (x.triangle ((p.trans q).trans r) s).exists_epi_pure y
  obtain ⟨u', c, π', hπ'⟩ := (x.triangle (p.trans q) r).exists_epi_pure u
  obtain ⟨a, b, π'', hπ''⟩ := (x.triangle p q).exists_epi_pure u'
  have h₁ := (x.triangle (p.trans q) r).epi_map_app π'' c
  have h₂ := (x.triangle ((p.trans q).trans r) s).epi_map_app
    (((x.triangle (p.trans q) r).functor.functor.map π'').app c ≫ π') d
  exact Units.ext (smul_iso_hom_injective
    (fun hz₀ => hy (IsZero.of_epi (((x.triangle ((p.trans q).trans r) s).functor.functor.map
      (((x.triangle (p.trans q) r).functor.functor.map π'').app c ≫ π')).app d ≫ π) hz₀))
    (((x.triangle ((p.trans q).trans r) s).functor.functor.mapIso
        ((x.tetrahedron p q r).iso a b c)).app d ≪≫
      (x.tetrahedron p (q.trans r) s).iso a (((x.triangle q r).functor.functor.obj b).obj c) d ≪≫
        ((x.triangle p ((q.trans r).trans s)).functor.functor.obj a).mapIso
          ((x.tetrahedron q r s).iso b c d))
    ((hz' a b c d).symm.trans (hz a b c d)))

open Classical in
/-- The scalar by which the pentagon on five vertices fails. -/
def defect (i j l m n : ι) : kˣ :=
  if h : ∃ (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (s : m ≤ n) (z : kˣ), x.PentagonAt p q r s z then
    h.choose_spec.choose_spec.choose_spec.choose_spec.choose else 1

variable [IsAlgClosed k]


theorem pentagonAt_defect {i j l m n : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (s : m ≤ n) :
    x.PentagonAt p q r s (x.defect i j l m n) := by
  obtain ⟨z, hz, -⟩ := x.existsUnique_pentagonAt p q r s
  have h : ∃ (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (s : m ≤ n) (z : kˣ),
      x.PentagonAt p q r s z := ⟨p, q, r, s, z, hz⟩
  rw [defect, dif_pos h]
  exact h.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

theorem defect_eq {i j l m n : ι} {p : i ≤ j} {q : j ≤ l} {r : l ≤ m} {s : m ≤ n} {z : kˣ}
    (h : x.PentagonAt p q r s z) : x.defect i j l m n = z :=
  (x.existsUnique_pentagonAt p q r s).unique (x.pentagonAt_defect p q r s) h

theorem defect_pullback (f : κ →o ι) {i j l m n : κ} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m)
    (s : m ≤ n) : (x.pullback f).defect i j l m n = x.defect (f i) (f j) (f l) (f m) (f n) :=
  (x.defect_eq (p := f.monotone p) (q := f.monotone q) (r := f.monotone r) (s := f.monotone s)
    ((x.pullback f).pentagonAt_defect p q r s)).symm

theorem defect_toPre (y : S.Simplex ι) {i j l m n : ι} (p : i ≤ j)
    (q : j ≤ l) (r : l ≤ m) (s : m ≤ n) : y.toPre.defect i j l m n = 1 :=
  y.toPre.defect_eq (p := p) (q := q) (r := r) (s := s) fun a b c d => by
    simpa using! y.pentagon p q r s a b c d

/-- Data with no defect are a simplex. -/
def toSimplex (hc : ∀ {i j l : ι} (p : i ≤ j) (q : j ≤ l), S.IsComposite (x.triangle p q))
    (h : ∀ {i j l m n : ι}, i ≤ j → j ≤ l → l ≤ m → m ≤ n → x.defect i j l m n = 1) :
    S.Simplex ι where
  edge := x.edge
  triangle := x.triangle
  triangle_isComposite := hc
  exists_unit i := S.exists_unit_of_composite (x.triangle (le_refl i) (le_refl i))
  tetrahedron := x.tetrahedron
  pentagon p q r s a b c d := by
    simpa [h p q r s] using! x.pentagonAt_defect p q r s a b c d

/-- The defects on six vertices satisfy the cocycle identity. -/
theorem defect_cocycle {i₀ i₁ i₂ i₃ i₄ i₅ : ι} (p₁ : i₀ ≤ i₁) (p₂ : i₁ ≤ i₂) (p₃ : i₂ ≤ i₃)
    (p₄ : i₃ ≤ i₄) (p₅ : i₄ ≤ i₅) :
    x.defect i₀ i₂ i₃ i₄ i₅ * x.defect i₀ i₁ i₂ i₄ i₅ * x.defect i₀ i₁ i₂ i₃ i₄ =
      x.defect i₁ i₂ i₃ i₄ i₅ * x.defect i₀ i₁ i₃ i₄ i₅ * x.defect i₀ i₁ i₂ i₃ i₅ := by
  have hz := @pentagonAt_defect _ _ _ _ _ _ x _ _
  obtain ⟨y, hy⟩ :=
    (S.isInvertible
      (x.edge i₀ i₅ ((((p₁.trans p₂).trans p₃).trans p₄).trans p₅))).exists_not_isZero
  let e₁ := x.triangle p₁ p₂
  let f₁ := x.triangle (p₁.trans p₂) p₃
  let d₁ := x.triangle ((p₁.trans p₂).trans p₃) p₄
  let q₀ := x.triangle (((p₁.trans p₂).trans p₃).trans p₄) p₅
  obtain ⟨xq, E, π, hπ⟩ := q₀.exists_epi_pure y
  obtain ⟨xf, D, π₁, hπ₁⟩ := d₁.exists_epi_pure xq
  obtain ⟨xe, C', π₂, hπ₂⟩ := f₁.exists_epi_pure xf
  obtain ⟨A, B, π₃, hπ₃⟩ := e₁.exists_epi_pure xe
  have hne : ¬ IsZero ((q₀.functor.functor.obj ((d₁.functor.functor.obj
      ((f₁.functor.functor.obj ((e₁.functor.functor.obj A).obj B)).obj C')).obj D)).obj E) := by
    have := f₁.epi_map_app π₃ C'
    have := d₁.epi_map_app ((f₁.functor.functor.map π₃).app C' ≫ π₂) D
    have := q₀.epi_map_app
      ((d₁.functor.functor.map ((f₁.functor.functor.map π₃).app C' ≫ π₂)).app D ≫ π₁) E
    refine fun hz => hy (@IsZero.of_epi _ _ _ _ _ ((q₀.functor.functor.map
      ((d₁.functor.functor.map ((f₁.functor.functor.map π₃).app C' ≫ π₂)).app D ≫ π₁)).app E ≫ π)
        ?_ hz)
    exact @epi_comp _ _ _ _ _ _ this _ hπ
  let AB := (e₁.functor.functor.obj A).obj B
  let BC := ((x.triangle p₂ p₃).functor.functor.obj B).obj C'
  let CD := ((x.triangle p₃ p₄).functor.functor.obj C').obj D
  let DE := ((x.triangle p₄ p₅).functor.functor.obj D).obj E
  let q₃ := x.triangle p₁ (((p₂.trans p₃).trans p₄).trans p₅)
  let iA := (x.tetrahedron p₁ p₂ p₃).iso A B C'
  let iB := (x.tetrahedron p₁ (p₂.trans p₃) p₄).iso A BC D
  let iC := (x.tetrahedron p₁ ((p₂.trans p₃).trans p₄) p₅).iso A
    (((x.triangle (p₂.trans p₃) p₄).functor.functor.obj BC).obj D) E
  let iD := (x.tetrahedron p₂ p₃ p₄).iso B C' D
  let iE := (x.tetrahedron p₂ (p₃.trans p₄) p₅).iso B CD E
  let iF := (x.tetrahedron p₃ p₄ p₅).iso C' D E
  let R := (q₀.functor.functor.mapIso ((d₁.functor.functor.mapIso iA).app D)).app E ≪≫
    (q₀.functor.functor.mapIso iB).app E ≪≫ iC ≪≫
      (q₃.functor.functor.obj A).mapIso
          (((x.triangle ((p₂.trans p₃).trans p₄) p₅).functor.functor.mapIso iD).app E) ≪≫
        (q₃.functor.functor.obj A).mapIso iE ≪≫
          (q₃.functor.functor.obj A).mapIso
            (((x.triangle p₂ ((p₃.trans p₄).trans p₅)).functor.functor.obj B).mapIso iF)
  let TOP := ((x.tetrahedron ((p₁.trans p₂).trans p₃) p₄ p₅).iso
      ((f₁.functor.functor.obj AB).obj C') D E).hom ≫
    ((x.tetrahedron (p₁.trans p₂) p₃ (p₄.trans p₅)).iso AB C' DE).hom ≫
      ((x.tetrahedron p₁ p₂ (p₃.trans (p₄.trans p₅))).iso A B
        (((x.triangle p₃ (p₄.trans p₅)).functor.functor.obj C').obj DE)).hom
  have h₁ : TOP = ((x.defect i₀ i₂ i₃ i₄ i₅ * x.defect i₀ i₁ i₂ i₄ i₅ *
      x.defect i₀ i₁ i₂ i₃ i₄ : kˣ) : k) • R.hom := by
    have r₁ := hz (p₁.trans p₂) p₃ p₄ p₅ AB C' D E
    have r₂ := hz p₁ p₂ (p₃.trans p₄) p₅ A B CD E
    have r₃ := congrArg (fun f => (q₀.functor.functor.map f).app E) (hz p₁ p₂ p₃ p₄ A B C' D)
    simp only [Functor.map_comp, NatTrans.comp_app, Composite.map_smul_left] at r₃
    simp only [TOP]
    rw [reassoc_of% r₁]
    simp only [Linear.smul_comp, Category.assoc]
    rw [AssocIso.naturality₃, reassoc_of% r₂]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, smul_smul]
    rw [reassoc_of% r₃]
    simp only [Linear.smul_comp, Category.assoc, smul_smul, AB, BC, CD,
      R, iA, iB, iC, iD, iE, iF, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
      AssocIso.naturality₂_assoc, Units.val_mul, mul_assoc, q₀, q₃, d₁, e₁, f₁]
  have h₂ : TOP = ((x.defect i₁ i₂ i₃ i₄ i₅ * x.defect i₀ i₁ i₃ i₄ i₅ *
      x.defect i₀ i₁ i₂ i₃ i₅ : kˣ) : k) • R.hom := by
    have r₁ := hz p₁ p₂ p₃ (p₄.trans p₅) A B C' DE
    have r₂ := hz p₁ (p₂.trans p₃) p₄ p₅ A BC D E
    have r₃ := congrArg (q₃.functor.functor.obj A).map (hz p₂ p₃ p₄ p₅ B C' D E)
    simp only [Functor.map_comp, Composite.map_smul_right] at r₃
    simp only [TOP]
    rw [r₁]
    simp only [Linear.comp_smul]
    rw [← AssocIso.naturality₁_assoc, reassoc_of% r₂]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, smul_smul]
    rw [r₃]
    simp only [Linear.comp_smul, smul_smul, BC, DE, AB,
      R, iA, iB, iC, iD, iE, iF, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
      Units.val_mul, q₀, q₃, d₁, e₁, f₁]
    congr 1
    ring
  exact Units.ext (smul_iso_hom_injective hne R (h₁.symm.trans h₂))

/-- The data with the isomorphism on each quadruple multiplied by a scalar. -/
def rescale (β : ι → ι → ι → ι → kˣ) : PreSimplex S ι where
  toSimplexFrame := x.toSimplexFrame
  tetrahedron {i j l m} p q r := (x.tetrahedron p q r).smul (β i j l m)

theorem defect_rescale (β : ι → ι → ι → ι → kˣ) {i j l m n : ι} (p : i ≤ j) (q : j ≤ l)
    (r : l ≤ m) (s : m ≤ n) :
    (x.rescale β).defect i j l m n = x.defect i j l m n *
      (β i l m n * β i j l n / (β j l m n * β i j m n * β i j l m)) := by
  refine (x.rescale β).defect_eq (p := p) (q := q) (r := r) (s := s) fun a b c d => ?_
  have h := x.pentagonAt_defect p q r s a b c d
  change ((β i l m n : k) • ((x.tetrahedron (p.trans q) r s).iso
        (((x.triangle p q).functor.functor.obj a).obj b) c d).hom) ≫
      ((β i j l n : k) • ((x.tetrahedron p q (r.trans s)).iso a b
        (((x.triangle r s).functor.functor.obj c).obj d)).hom) =
    ((x.defect i j l m n *
        (β i l m n * β i j l n / (β j l m n * β i j m n * β i j l m)) : kˣ) : k) •
      (((x.triangle ((p.trans q).trans r) s).functor.functor.map
          ((β i j l m : k) • ((x.tetrahedron p q r).iso a b c).hom)).app d ≫
        ((β i j m n : k) • ((x.tetrahedron p (q.trans r) s).iso a
          (((x.triangle q r).functor.functor.obj b).obj c) d).hom) ≫
          ((x.triangle p ((q.trans r).trans s)).functor.functor.obj a).map
            ((β j l m n : k) • ((x.tetrahedron q r s).iso b c d).hom))
  erw [(x.triangle ((p.trans q).trans r) s).map_smul_left,
    (x.triangle p ((q.trans r).trans s)).map_smul_right]
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul, h, Units.val_mul,
    Units.val_div_eq_div_val]
  congr 1
  field_simp

/-- The scalars that remove the defects on quintuples with a vertex repeated three times. -/
def normaliser (a b c d : ι) : kˣ :=
  if a = b ∧ b < c then x.defect a a a c d
  else if b = c ∧ a < b ∧ c < d then (x.defect a b b b d)⁻¹
  else if c = d ∧ a < b ∧ b < c then x.defect a b c c c
  else 1

/-- The data rescaled so that the pentagons with a repeated vertex hold. -/
def normalise : PreSimplex S ι :=
  x.rescale x.normaliser

variable (hx : ∀ a : ι, x.defect a a a a a = 1)

include hx

private theorem defect_self (a : ι) : x.normalise.defect a a a a a = 1 := by
  rw [normalise, x.defect_rescale _ le_rfl le_rfl le_rfl le_rfl]
  simp [normaliser, hx]

private theorem defect_four_left {a b : ι} (h : a ≤ b) : x.normalise.defect a a a a b = 1 := by
  have := x.normalise.defect_cocycle (le_refl a) (le_refl a) (le_refl a) (le_refl a) h
  simpa [x.defect_self hx] using this

private theorem defect_four_right {a b : ι} (h : a ≤ b) : x.normalise.defect a b b b b = 1 := by
  have := x.normalise.defect_cocycle h (le_refl b) (le_refl b) (le_refl b) (le_refl b)
  simpa [x.defect_self hx] using this

private theorem defect_three_left {a c d : ι} (p : a ≤ c) (q : c ≤ d) :
    x.normalise.defect a a a c d = 1 := by
  obtain rfl | h := eq_or_lt_of_le p
  · exact x.defect_four_left hx q
  rw [normalise, x.defect_rescale _ le_rfl le_rfl p q]
  simp [normaliser, h, h.ne, (lt_of_lt_of_le h q), (lt_of_lt_of_le h q).ne]

private theorem defect_three_middle {a b d : ι} (p : a ≤ b) (q : b ≤ d) :
    x.normalise.defect a b b b d = 1 := by
  obtain rfl | h := eq_or_lt_of_le p
  · exact x.defect_four_left hx q
  obtain rfl | h' := eq_or_lt_of_le q
  · exact x.defect_four_right hx p
  rw [normalise, x.defect_rescale _ p le_rfl le_rfl q]
  simp [normaliser, h, h.ne, h', h'.ne]

private theorem defect_three_right {a b c : ι} (p : a ≤ b) (q : b ≤ c) :
    x.normalise.defect a b c c c = 1 := by
  obtain rfl | h := eq_or_lt_of_le p
  · have := x.normalise.defect_cocycle (le_refl a) (le_refl a) q (le_refl c) (le_refl c)
    simpa [x.defect_three_left hx q le_rfl] using this
  obtain rfl | h' := eq_or_lt_of_le q
  · exact x.defect_four_right hx p
  rw [normalise, x.defect_rescale _ p q le_rfl le_rfl]
  simp [normaliser, h, h.ne, h', h'.ne, (h.trans h'), (h.trans h').ne]

/-- After normalising, every pentagon with a repeated vertex holds. -/
theorem defect_normalise_of_eq {i j l m n : ι} (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) (s : m ≤ n)
    (h : i = j ∨ j = l ∨ l = m ∨ m = n) : x.normalise.defect i j l m n = 1 := by
  rcases h with rfl | rfl | rfl | rfl
  · have := x.normalise.defect_cocycle (le_refl i) (le_refl i) q r s
    simpa [x.defect_three_left hx (q.trans r) s, x.defect_three_left hx q (r.trans s),
      x.defect_three_left hx q r] using this
  · have := x.normalise.defect_cocycle p (le_refl j) (le_refl j) r s
    simpa [x.defect_three_left hx r s, x.defect_three_middle hx p (r.trans s),
      x.defect_three_middle hx p r] using this
  · have := x.normalise.defect_cocycle p q (le_refl l) (le_refl l) s
    simpa [x.defect_three_middle hx q s, x.defect_three_middle hx (p.trans q) s,
      x.defect_three_right hx p q] using this
  · have := x.normalise.defect_cocycle p q r (le_refl m) (le_refl m)
    simpa [x.defect_three_right hx q r, x.defect_three_right hx (p.trans q) r,
      x.defect_three_right hx p (q.trans r)] using this

omit hx in
/-- Normalising does not change the pentagons on five distinct vertices. -/
theorem defect_normalise_of_lt {i j l m n : ι} (p : i < j) (q : j < l) (r : l < m) (s : m < n) :
    x.normalise.defect i j l m n = x.defect i j l m n := by
  rw [normalise, x.defect_rescale _ p.le q.le r.le s.le]
  simp [normaliser, p.ne, q.ne, r.ne, s.ne, (p.trans q).ne, (q.trans r).ne, (r.trans s).ne]

end PreSimplex

end TensorCat.BimodClass
