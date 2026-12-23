/-
The element of the extended Bloch group does not depend on the decoration.
-/
import Canon.Lemmas.Ptolemy.DecorationIndependenceMoves
import Canon.Lemmas.Ptolemy.DecorationValue
import Canon.Lemmas.Ptolemy.TupleTarget

/-!
# Independence of the decoration

Two generic decorations of conjugate representations give the same element of the extended
pre-Bloch group, whatever their cosets at cusps or at interior vertices.

Route: the source subdivides to make decorations generic and changes them by diagonal matrices.
Here auxiliary cosets at the edges, the faces and the tetrahedra, equivariant through the frames
of one decoration, split the class of each tetrahedron into terms with one decorated vertex by
five-term relations. At each vertex the gallery `Ptolemy.exists_homologous_scaled` changes these
terms by a coboundary that cancels across the face pairings; the final scaling keeps every
flattening, so `Ptolemy.sum_simplexElement_eq_of_isLogarithm` absorbs it.

## Main results

* `Ptolemy.cosetClass_eq_sum_flags`: the subdivided class of four cosets.
* `Ptolemy.sum_cosetClass_galleryCoset`: the classes after the galleries.
* `Ptolemy.DecoratedRepresentation.sum_simplexElement_eq_of_conj`: independence of the decoration.
-/

noncomputable section

open Matrix

universe u v

namespace Ptolemy

variable {n : ℕ}

/-! ### Representatives of orbits -/

section Orbit

variable {G A : Type*} [Group G] [MulAction G A]

variable (G) in
/-- The chosen point of an orbit. -/
def orbitBase (x : A) : A :=
  (Quotient.mk (MulAction.orbitRel G A) x).out

lemma orbitBase_smul (a : G) (x : A) : orbitBase G (a • x) = orbitBase G x :=
  congrArg Quotient.out (Quotient.sound (MulAction.mem_orbit x a))

variable (G) in
lemma exists_smul_orbitBase (x : A) : ∃ a : G, a • orbitBase G x = x :=
  MulAction.mem_orbit_symm.1 <| MulAction.orbitRel_apply.1 <|
    Quotient.mk_out (s := MulAction.orbitRel G A) x

variable (G) in
/-- An element taking the chosen point of the orbit of `x` to `x`. -/
def transporter (x : A) : G :=
  (exists_smul_orbitBase G x).choose

lemma transporter_smul_orbitBase (x : A) : transporter G x • orbitBase G x = x :=
  (exists_smul_orbitBase G x).choose_spec

lemma transporter_mem_stabilizer (a : G) (x : A) :
    ((transporter G (a • x))⁻¹ * (a * transporter G x)) • orbitBase G x = orbitBase G x := by
  rw [mul_smul, mul_smul, transporter_smul_orbitBase, inv_smul_eq_iff, ← orbitBase_smul a x,
    transporter_smul_orbitBase]

end Orbit

/-! ### General position -/

lemma IsGeneralPosition.translate {k : ℕ} {x : Fin (k + 1) → Coset n} (hx : IsGeneralPosition x)
    (a : SpecialLinearGroup (Fin n) ℂ) : IsGeneralPosition (a • x) :=
  (cosetTuples (G := SpecialLinearGroup (Fin n) ℂ) fun g => ⟨g, fun _ => rfl⟩).smul_mem a hx

lemma quadGeneric_iff {q : Fin 4 → Coset n} : QuadGeneric q ↔ IsGeneralPosition q :=
  (cosetTuples_mem_three_iff
    (h := fun g : SpecialLinearGroup (Fin n) ℂ => ⟨g, fun _ => rfl⟩) q).symm

lemma IsGeneralPosition.fiveGeneric {q : Fin 5 → Coset n} (hq : IsGeneralPosition q) :
    FiveGeneric q :=
  fiveGeneric_of_mem (h := fun g : SpecialLinearGroup (Fin n) ℂ => ⟨g, fun _ => rfl⟩) hq

/-- One coset, translated, is a cone point for finitely many tuples. -/
lemma exists_cone_translate {ι : Type*} [Finite ι] {k : ℕ}
    (h : ι → SpecialLinearGroup (Fin n) ℂ) (x : ι → Fin (k + 1) → Coset n)
    (hx : ∀ i, IsGeneralPosition (x i)) :
    ∃ z, ∀ i, IsGeneralPosition (Fin.cons (h i • z) (x i)) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨z, hz⟩ := exists_cone_point (Finset.univ.image fun i => (h i)⁻¹ • x i) fun y hy => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
    exact (hx i).translate _
  refine ⟨z, fun i => ?_⟩
  have e := (hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).translate (h i)
  rwa [show h i • (Fin.cons z ((h i)⁻¹ • x i) : Fin (k + 2) → Coset n) =
    Fin.cons (h i • z) (x i) from funext (Fin.cases rfl fun l => smul_inv_smul (h i) (x i l))] at e

/-! ### Subdivision of one tetrahedron -/

/-- The part of a face in the subdivided class. -/
def faceClass (r : Fin 3 → Coset n) (E : Fin 3 → Coset n) (F : Coset n) :
    ExtendedBloch.PreBlochGroup :=
  cosetClass ![r 0, r 1, r 2, F] - ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) •
    cosetClass ![r (j.succAbove 0), r (j.succAbove 1), E j, F]

/-- The alternating sum over the flags at the faces, edges and vertices of a tetrahedron. -/
def flagSum {A : Type*} [AddCommGroup A] (K : Fin 4 → Fin 3 → Fin 2 → A) : A :=
  ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) •
    ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • ∑ l : Fin 2, (-1 : ℤ) ^ (l : ℕ) • K i j l

lemma flagSum_sub {A : Type*} [AddCommGroup A] (K K' : Fin 4 → Fin 3 → Fin 2 → A) :
    flagSum (fun i j l => K i j l - K' i j l) = flagSum K - flagSum K' := by
  simp only [flagSum, zsmul_sub, Finset.sum_sub_distrib]

/-- A sum that does not see the faces vanishes. -/
lemma sum_edge_eq_zero {A : Type*} [AddCommGroup A] (H : (Fin 2 → Fin 4) → A) :
    ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) •
      H (i.succAbove ∘ j.succAbove) = 0 := by
  refine Eq.trans ?_ (DecoratedSimplex.sum_sum_succAbove H)
  simp only [Finset.smul_sum, smul_smul]

/-- A sum that does not see the edges vanishes. -/
lemma sum_vertex_eq_zero {A : Type*} [AddCommGroup A] (H : Fin 3 → A) :
    ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • ∑ l : Fin 2, (-1 : ℤ) ^ (l : ℕ) • H (j.succAbove l) = 0 := by
  simp [Fin.sum_univ_three, Fin.sum_univ_two, Fin.succAbove]
  abel

variable {q : Fin 4 → Coset n} {E : (Fin 2 → Fin 4) → Coset n} {F : Fin 4 → Coset n}
  {T : Coset n}

/-- The class of four cosets, subdivided by auxiliary cosets. -/
theorem cosetClass_eq_sum_flags (hn : 2 ≤ n)
    (hT : IsGeneralPosition ![q 0, q 1, q 2, q 3, T])
    (hF : ∀ i : Fin 4,
      IsGeneralPosition ![q (i.succAbove 0), q (i.succAbove 1), q (i.succAbove 2), F i, T])
    (hE : ∀ (i : Fin 4) (j : Fin 3), IsGeneralPosition ![q (i.succAbove (j.succAbove 0)),
      q (i.succAbove (j.succAbove 1)), E (i.succAbove ∘ j.succAbove), F i, T]) :
    cosetClass q = -flagSum (fun i j l => cosetClass ![q (i.succAbove (j.succAbove l)),
        E (i.succAbove ∘ j.succAbove), F i, T]) -
      ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • faceClass (fun k => q (i.succAbove k))
        (fun j => E (i.succAbove ∘ j.succAbove)) (F i) := by
  have five : ∀ {a b c d e : Coset n}, IsGeneralPosition ![a, b, c, d, e] →
      cosetClass ![b, c, d, e] - cosetClass ![a, c, d, e] + cosetClass ![a, b, d, e] -
        cosetClass ![a, b, c, e] + cosetClass ![a, b, c, d] = 0 := by
    intro a b c d e h
    refine Eq.trans ?_ (sum_cosetClass_eq_zero hn h.fiveGeneric)
    have o : ∀ (i : Fin 5) (y : Fin 4 → Coset n),
        (∀ l, ![a, b, c, d, e] (i.succAbove l) = y l) →
        cosetClass (fun l => ![a, b, c, d, e] (i.succAbove l)) = cosetClass y :=
      fun i y hy => congrArg cosetClass (funext hy)
    rw [Fin.sum_univ_five, o 0 ![b, c, d, e] fun l => by fin_cases l <;> rfl,
      o 1 ![a, c, d, e] fun l => by fin_cases l <;> rfl,
      o 2 ![a, b, d, e] fun l => by fin_cases l <;> rfl,
      o 3 ![a, b, c, e] fun l => by fin_cases l <;> rfl,
      o 4 ![a, b, c, d] fun l => by fin_cases l <;> rfl]
    simp
    abel
  have hq : ![q 0, q 1, q 2, q 3] = q := funext fun l => by fin_cases l <;> rfl
  have top : cosetClass q = -∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) •
      cosetClass ![q (i.succAbove 0), q (i.succAbove 1), q (i.succAbove 2), T] := by
    have h := five hT
    rw [hq] at h
    simp only [Fin.sum_univ_four, Fin.succAbove]
    simp
    linear_combination (norm := abel) h
  have face : ∀ i : Fin 4,
      cosetClass ![q (i.succAbove 0), q (i.succAbove 1), q (i.succAbove 2), T] =
        ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • cosetClass ![q (i.succAbove (j.succAbove 0)),
            q (i.succAbove (j.succAbove 1)), F i, T] +
          cosetClass ![q (i.succAbove 0), q (i.succAbove 1), q (i.succAbove 2), F i] := by
    intro i
    have h := five (hF i)
    obtain ⟨e₀, e₁, e₂, e₃, e₄, e₅⟩ : (0 : Fin 3).succAbove 0 = 1 ∧ (0 : Fin 3).succAbove 1 = 2 ∧
        (1 : Fin 3).succAbove 0 = 0 ∧ (1 : Fin 3).succAbove 1 = 2 ∧
        (2 : Fin 3).succAbove 0 = 0 ∧ (2 : Fin 3).succAbove 1 = 1 := by decide
    simp only [Fin.sum_univ_three, e₀, e₁, e₂, e₃, e₄, e₅]
    norm_num
    linear_combination (norm := abel) -(1 : ℤ) • h
  have edge : ∀ (i : Fin 4) (j : Fin 3), cosetClass ![q (i.succAbove (j.succAbove 0)),
      q (i.succAbove (j.succAbove 1)), F i, T] =
      ∑ l : Fin 2, (-1 : ℤ) ^ (l : ℕ) • cosetClass ![q (i.succAbove (j.succAbove l)),
          E (i.succAbove ∘ j.succAbove), F i, T] +
        cosetClass ![q ((i.succAbove ∘ j.succAbove) 0), q ((i.succAbove ∘ j.succAbove) 1),
          E (i.succAbove ∘ j.succAbove), T] -
        cosetClass ![q (i.succAbove (j.succAbove 0)), q (i.succAbove (j.succAbove 1)),
          E (i.succAbove ∘ j.succAbove), F i] := by
    intro i j
    have h := five (hE i j)
    simp [Fin.sum_univ_two]
    linear_combination (norm := abel) h
  rw [top]
  simp only [face, edge, faceClass, flagSum, zsmul_add, zsmul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [sum_edge_eq_zero fun e => cosetClass ![q (e 0), q (e 1), E e, T]]
  abel

/-! ### Galleries of pairs -/

/-- A gallery from the first coset of a pair to a scaling of the second, invariant under the
stabiliser of the pair, with its correction. -/
structure PairGallery (p : Coset n × Coset n) where
  /-- The last coset. -/
  last : Coset n
  /-- The scaling at the last coset. -/
  scale : ℕ → ℂ
  /-- The cosets to avoid. -/
  avoid : Finset (Coset n)
  /-- The correction. -/
  term : Coset n → Coset n → ExtendedBloch.PreBlochGroup
  isScaled : IsScaled last p.2 scale
  smul_last : ∀ h ∈ pairStabilizer p.1 p.2, h • last = last
  term_smul : ∀ h ∈ pairStabilizer p.1 p.2, ∀ a b, term (h • a) (h • b) = term a b
  sum_eq_zero : ∀ a : Fin 3 → Coset n, (∀ s ∈ avoid, QuadGeneric (quad s a)) →
    cosetClass (quad last a) - cosetClass (quad p.1 a) + term (a 1) (a 2) - term (a 0) (a 2) +
      term (a 0) (a 1) = 0

lemma nonempty_pairGallery (p : Coset n × Coset n) : Nonempty (PairGallery p) :=
  have ⟨y, d, hd, hy, S, ψ, hψ, e⟩ := exists_homologous_scaled p.1 p.2
  ⟨⟨y, d, S, ψ, hd, hy, hψ, e⟩⟩

/-- The chosen gallery of a pair. -/
def pairGallery (p : Coset n × Coset n) : PairGallery p :=
  (nonempty_pairGallery p).some

/-- The end of the gallery of a pair, moved along with the pair. -/
def galleryCoset (p : Coset n × Coset n) : Coset n :=
  transporter (SpecialLinearGroup (Fin n) ℂ) p •
    (pairGallery (orbitBase (SpecialLinearGroup (Fin n) ℂ) p)).last

/-- The scaling at the end of the gallery of a pair. -/
def galleryScale (p : Coset n × Coset n) : ℕ → ℂ :=
  (pairGallery (orbitBase (SpecialLinearGroup (Fin n) ℂ) p)).scale

/-- The cosets to avoid in the gallery of a pair. -/
def gallerySet (p : Coset n × Coset n) : Set (Coset n) :=
  (transporter (SpecialLinearGroup (Fin n) ℂ) p • ·) ''
    ((pairGallery (orbitBase (SpecialLinearGroup (Fin n) ℂ) p)).avoid : Set (Coset n))

/-- The correction of the gallery of a pair. -/
def galleryTerm (p : Coset n × Coset n) (a b : Coset n) : ExtendedBloch.PreBlochGroup :=
  (pairGallery (orbitBase (SpecialLinearGroup (Fin n) ℂ) p)).term
    ((transporter (SpecialLinearGroup (Fin n) ℂ) p)⁻¹ • a)
    ((transporter (SpecialLinearGroup (Fin n) ℂ) p)⁻¹ • b)

lemma galleryCoset_smul (a : SpecialLinearGroup (Fin n) ℂ) (p : Coset n × Coset n) :
    galleryCoset (a • p) = a • galleryCoset p := by
  have h := (pairGallery (orbitBase (SpecialLinearGroup (Fin n) ℂ) p)).smul_last _
    ⟨congrArg Prod.fst (transporter_mem_stabilizer a p),
      congrArg Prod.snd (transporter_mem_stabilizer a p)⟩
  rw [mul_smul, mul_smul, inv_smul_eq_iff] at h
  unfold galleryCoset
  rw [orbitBase_smul]
  exact h.symm

lemma galleryScale_smul (a : SpecialLinearGroup (Fin n) ℂ) (p : Coset n × Coset n) :
    galleryScale (a • p) = galleryScale p := by
  unfold galleryScale
  rw [orbitBase_smul]

lemma galleryTerm_smul (a : SpecialLinearGroup (Fin n) ℂ) (p : Coset n × Coset n)
    (x y : Coset n) : galleryTerm (a • p) (a • x) (a • y) = galleryTerm p x y := by
  have key := (pairGallery (orbitBase (SpecialLinearGroup (Fin n) ℂ) p)).term_smul _
    ⟨congrArg Prod.fst (transporter_mem_stabilizer a p),
      congrArg Prod.snd (transporter_mem_stabilizer a p)⟩
      ((transporter (SpecialLinearGroup (Fin n) ℂ) p)⁻¹ • x)
      ((transporter (SpecialLinearGroup (Fin n) ℂ) p)⁻¹ • y)
  simp only [mul_smul, smul_inv_smul] at key
  unfold galleryTerm
  rw [orbitBase_smul]
  exact key

lemma gallerySet_finite (p : Coset n × Coset n) : (gallerySet p).Finite :=
  (Finset.finite_toSet _).image _

lemma isScaled_galleryCoset (p : Coset n × Coset n) :
    IsScaled (galleryCoset p) p.2 (galleryScale p) := by
  intro q i t hq ht
  set h := transporter (SpecialLinearGroup (Fin n) ℂ) p
  have key := (pairGallery (orbitBase (SpecialLinearGroup (Fin n) ℂ) p)).isScaled
    (fun l => h⁻¹ • q l) i t
    (by show h⁻¹ • q i = _; rw [hq, inv_smul_eq_iff]; rfl) ht
  rw [cosetDet_smul _ ht] at key
  refine Eq.trans ?_ key
  rw [← cosetDet_smul h⁻¹ ht]
  refine congrArg (fun q => cosetDet q t) (funext fun l => ?_)
  rcases eq_or_ne l i with rfl | hl
  · simp only [Function.update_self]
    rw [inv_smul_eq_iff]
    exact (congrArg Prod.snd
      (transporter_smul_orbitBase (G := SpecialLinearGroup (Fin n) ℂ) p)).symm
  · simp [Function.update_of_ne hl]

lemma cosetClass_galleryCoset (hn : 2 ≤ n) (p : Coset n × Coset n) {a b c : Coset n}
    (h : ∀ s ∈ gallerySet p, IsGeneralPosition ![s, a, b, c]) :
    cosetClass ![galleryCoset p, a, b, c] - cosetClass ![p.1, a, b, c] + galleryTerm p b c -
      galleryTerm p a c + galleryTerm p a b = 0 := by
  set k := transporter (SpecialLinearGroup (Fin n) ℂ) p with hk
  have hmove : ∀ z : Coset n,
      k • quad z ![k⁻¹ • a, k⁻¹ • b, k⁻¹ • c] = ![k • z, a, b, c] := fun z =>
    funext fun l => by fin_cases l <;> simp [quad]
  have key := (pairGallery (orbitBase (SpecialLinearGroup (Fin n) ℂ) p)).sum_eq_zero
    ![k⁻¹ • a, k⁻¹ • b, k⁻¹ • c] fun s hs => by
    have e := (h _ ⟨s, hs, rfl⟩).translate k⁻¹
    rw [← hmove, inv_smul_smul] at e
    exact quadGeneric_iff.2 e
  have hcls : ∀ z : Coset n, cosetClass (quad z ![k⁻¹ • a, k⁻¹ • b, k⁻¹ • c]) =
      cosetClass ![k • z, a, b, c] := fun z => by
    rw [← hmove z]
    exact (cosetClass_smul hn k _).symm
  rw [hcls, hcls, show k • (orbitBase (SpecialLinearGroup (Fin n) ℂ) p).1 = p.1 from
    congrArg Prod.fst (transporter_smul_orbitBase (G := SpecialLinearGroup (Fin n) ℂ) p)] at key
  exact key

/-! ### Auxiliary cosets -/

/-- The element that carries the base of the orbit of two cosets to them. -/
abbrev pairShift (a b : Coset n) : SpecialLinearGroup (Fin n) ℂ :=
  transporter (SpecialLinearGroup (Fin n) ℂ) (a, b)

lemma pairShift_smul {a b : Coset n} (h : IsGeneralPosition ![a, b])
    (x : SpecialLinearGroup (Fin n) ℂ) : pairShift (x • a) (x • b) = x * pairShift a b := by
  set k := transporter (SpecialLinearGroup (Fin n) ℂ) (a, b)
  set k' := transporter (SpecialLinearGroup (Fin n) ℂ) (x • (a, b))
  have hs := transporter_mem_stabilizer x (a, b)
  have hk := transporter_smul_orbitBase (G := SpecialLinearGroup (Fin n) ℂ) (a, b)
  set o := orbitBase (SpecialLinearGroup (Fin n) ℂ) (a, b)
  have : k * (k'⁻¹ * (x * k)) * k⁻¹ = 1 := by
    have hfix : (k * (k'⁻¹ * (x * k)) * k⁻¹) • ((a, b) : Coset n × Coset n) = (a, b) := by
      conv_lhs => rw [← hk]
      rw [← mul_smul, inv_mul_cancel_right, mul_smul, hs, hk]
    refine eq_one_of_smul_eq_of_mem
      (h := fun g : SpecialLinearGroup (Fin n) ℂ => ⟨g, fun _ => rfl⟩) (k := 0) h fun i => ?_
    fin_cases i
    · exact congrArg Prod.fst hfix
    · exact congrArg Prod.snd hfix
  show k' = x * k
  rw [mul_inv_eq_one, mul_eq_left, inv_mul_eq_one] at this
  exact this

section Global

variable {τ : Type v} {g : TetrahedralGluing τ} (Q Q' : τ → Fin 4 → Coset n)

/-- The contribution of a face to the change of the subdivided class. -/
def faceRemainder (Z₁ Z₂ : Coset n) (r r' : Fin 3 → Coset n) : ExtendedBloch.PreBlochGroup :=
  faceClass r (fun j => pairShift (r (j.succAbove 0)) (r (j.succAbove 1)) • Z₁)
      (pairShift (r 0) (r 1) • Z₂) -
    faceClass (fun k => galleryCoset (r k, r' k))
      (fun j => pairShift (r (j.succAbove 0)) (r (j.succAbove 1)) • Z₁)
      (pairShift (r 0) (r 1) • Z₂) +
    ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) • ∑ l : Fin 2, (-1 : ℤ) ^ (l : ℕ) •
      galleryTerm (r (j.succAbove l), r' (j.succAbove l))
        (pairShift (r (j.succAbove 0)) (r (j.succAbove 1)) • Z₁) (pairShift (r 0) (r 1) • Z₂)

lemma faceRemainder_smul (hn : 2 ≤ n) (Z₁ Z₂ : Coset n) {r r' : Fin 3 → Coset n}
    (hr : IsGeneralPosition r) (a : SpecialLinearGroup (Fin n) ℂ) :
    faceRemainder Z₁ Z₂ (a • r) (a • r') = faceRemainder Z₁ Z₂ r r' := by
  have hpair : ∀ i j : Fin 3, i ≠ j → IsGeneralPosition ![r i, r j] := fun i j hij => by
    have he : Function.Injective ![i, j] := by
      intro u v huv
      fin_cases u <;> fin_cases v <;> simp_all [eq_comm]
    convert hr.comp he using 1
    funext l
    fin_cases l <;> rfl
  have hE : ∀ j : Fin 3, pairShift ((a • r) (j.succAbove 0)) ((a • r) (j.succAbove 1)) • Z₁ =
      a • pairShift (r (j.succAbove 0)) (r (j.succAbove 1)) • Z₁ := fun j => by
    rw [Pi.smul_apply, Pi.smul_apply, pairShift_smul
      (hpair _ _ (Fin.succAbove_right_injective.ne (by decide))), mul_smul]
  have hF : pairShift ((a • r) 0) ((a • r) 1) • Z₂ = a • pairShift (r 0) (r 1) • Z₂ := by
    rw [Pi.smul_apply, Pi.smul_apply, pairShift_smul (hpair _ _ (by decide)), mul_smul]
  have hG : ∀ k, galleryCoset ((a • r) k, (a • r') k) = a • galleryCoset (r k, r' k) := fun k =>
    galleryCoset_smul a (r k, r' k)
  have hψ : ∀ k x y, galleryTerm ((a • r) k, (a • r') k) (a • x) (a • y) =
      galleryTerm (r k, r' k) x y := fun k => galleryTerm_smul a (r k, r' k)
  have hK : ∀ (w : Fin 3 → Coset n) (E : Fin 3 → Coset n) (F : Coset n),
      faceClass (fun k => a • w k) (fun j => a • E j) (a • F) = faceClass w E F := by
    intro w E F
    have hc : ∀ x y z u : Coset n, cosetClass ![a • x, a • y, a • z, a • u] =
        cosetClass ![x, y, z, u] := fun x y z u => by
      rw [← cosetClass_smul hn a ![x, y, z, u]]
      exact congrArg cosetClass (funext fun l => by fin_cases l <;> rfl)
    simp only [faceClass, hc]
  simp only [faceRemainder, hE, hF, hG, hψ]
  rw [← hK r, ← hK fun k => galleryCoset (r k, r' k)]
  rfl

variable [Fintype τ] (ε : τ → ℤ)

/-- The galleries keep the sum of the classes. -/
theorem sum_cosetClass_galleryCoset (hn : 2 ≤ n)
    (hsign : ∀ f : τ × Fin 4, ε (g.partner f).1 * (-1) ^ ((g.partner f).2 : ℕ) =
      -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    (hglue : ∀ f : τ × Fin 4, ∃ a : SpecialLinearGroup (Fin n) ℂ, ∀ k : Fin 3,
      Q (g.partner f).1 ((g.partner f).2.succAbove k) = a • Q f.1 (f.2.succAbove k) ∧
      Q' (g.partner f).1 ((g.partner f).2.succAbove k) = a • Q' f.1 (f.2.succAbove k))
    (hQ : ∀ t, IsGeneralPosition (Q t))
    (hW : ∀ t, IsGeneralPosition fun i => galleryCoset (Q t i, Q' t i)) :
    ∑ t, ε t • cosetClass (fun i => galleryCoset (Q t i, Q' t i)) =
      ∑ t, ε t • cosetClass (Q t) := by
  classical
  let W : Bool → τ → Fin 4 → Coset n := fun b t =>
    cond b (fun i => galleryCoset (Q t i, Q' t i)) (Q t)
  have hWgp : ∀ b t, IsGeneralPosition (W b t) := fun b t => by
    cases b
    · exact hQ t
    · exact hW t
  have hsub : ∀ {k : ℕ} (b : Bool) (t : τ) (e : Fin (k + 1) → Fin 4), Function.Injective e →
      IsGeneralPosition (W b t ∘ e) := fun b t e he => (hWgp b t).comp he
  let eh : τ → Fin 4 → Fin 3 → SpecialLinearGroup (Fin n) ℂ := fun t i j =>
    pairShift (Q t (i.succAbove (j.succAbove 0))) (Q t (i.succAbove (j.succAbove 1)))
  let fh : τ → Fin 4 → SpecialLinearGroup (Fin n) ℂ := fun t i =>
    pairShift (Q t (i.succAbove 0)) (Q t (i.succAbove 1))
  let th : τ → SpecialLinearGroup (Fin n) ℂ := fun t => pairShift (Q t 0) (Q t 1)
  let C := Σ x : τ × Fin 4 × Fin 3 × Fin 2, ↥(gallerySet
    (Q x.1 (x.2.1.succAbove (x.2.2.1.succAbove x.2.2.2)),
      Q' x.1 (x.2.1.succAbove (x.2.2.1.succAbove x.2.2.2))))
  have : ∀ p : Coset n × Coset n, Finite ↥(gallerySet p) := fun p =>
    (gallerySet_finite p).to_subtype
  have : Finite C := inferInstance
  have hpad : ∀ s : Coset n, ∃ y, IsGeneralPosition ![y, s] := fun s => by
    obtain ⟨y, hy⟩ := exists_cone_point {(fun _ => s : Fin 1 → Coset n)} fun x hx => by
      rw [Finset.mem_singleton.1 hx]
      exact (cosetTuples (G := SpecialLinearGroup (Fin n) ℂ)
        fun g => ⟨g, fun _ => rfl⟩).single_mem s
    exact ⟨y, by
      convert hy _ (Finset.mem_singleton_self _) using 1
      funext l
      fin_cases l <;> rfl⟩
  choose pad hpad using hpad
  obtain ⟨Z₁, hZ₁⟩ := exists_cone_translate (k := 1)
    (Sum.elim (fun x : (τ × Fin 4 × Fin 3) × Bool => eh x.1.1 x.1.2.1 x.1.2.2)
      (fun x : C => eh x.1.1 x.1.2.1 x.1.2.2.1))
    (Sum.elim (fun x => W x.2 x.1.1 ∘ (x.1.2.1.succAbove ∘ x.1.2.2.succAbove))
      (fun x : C => ![pad (x.2 : Coset n), (x.2 : Coset n)]))
    (by
      rintro (x | x)
      · exact hsub _ _ _ (Fin.succAbove_right_injective.comp Fin.succAbove_right_injective)
      · exact hpad _)
  obtain ⟨Z₂, hZ₂⟩ := exists_cone_translate (k := 2)
    (Sum.elim (fun x : (τ × Fin 4) × Bool => fh x.1.1 x.1.2)
      (Sum.elim (fun x : (τ × Fin 4 × Fin 3) × Bool => fh x.1.1 x.1.2.1)
        (fun x : C => fh x.1.1 x.1.2.1)))
    (Sum.elim (fun x => W x.2 x.1.1 ∘ x.1.2.succAbove)
      (Sum.elim
        (fun x => Fin.cons (eh x.1.1 x.1.2.1 x.1.2.2 • Z₁)
          (W x.2 x.1.1 ∘ (x.1.2.1.succAbove ∘ x.1.2.2.succAbove)))
        (fun x : C => Fin.cons (eh x.1.1 x.1.2.1 x.1.2.2.1 • Z₁)
          ![pad (x.2 : Coset n), (x.2 : Coset n)])))
    (by
      rintro (x | x | x)
      · exact hsub _ _ _ Fin.succAbove_right_injective
      · exact hZ₁ (.inl x)
      · exact hZ₁ (.inr x))
  obtain ⟨Z₃, hZ₃⟩ := exists_cone_translate (k := 3)
    (Sum.elim (fun x : τ × Bool => th x.1)
      (Sum.elim (fun x : (τ × Fin 4) × Bool => th x.1.1)
        (Sum.elim (fun x : (τ × Fin 4 × Fin 3) × Bool => th x.1.1) (fun x : C => th x.1.1))))
    (Sum.elim (fun x => W x.2 x.1)
      (Sum.elim (fun x => Fin.cons (fh x.1.1 x.1.2 • Z₂) (W x.2 x.1.1 ∘ x.1.2.succAbove))
        (Sum.elim
          (fun x => Fin.cons (fh x.1.1 x.1.2.1 • Z₂) (Fin.cons (eh x.1.1 x.1.2.1 x.1.2.2 • Z₁)
            (W x.2 x.1.1 ∘ (x.1.2.1.succAbove ∘ x.1.2.2.succAbove))))
          (fun x : C => Fin.cons (fh x.1.1 x.1.2.1 • Z₂)
            (Fin.cons (eh x.1.1 x.1.2.1 x.1.2.2.1 • Z₁)
              ![pad (x.2 : Coset n), (x.2 : Coset n)])))))
    (by
      rintro (x | x | x | x)
      · exact hWgp _ _
      · exact hZ₂ (.inl x)
      · exact hZ₂ (.inr (.inl x))
      · exact hZ₂ (.inr (.inr x)))
  let E : τ → (Fin 2 → Fin 4) → Coset n := fun t e => pairShift (Q t (e 0)) (Q t (e 1)) • Z₁
  let F : τ → Fin 4 → Coset n := fun t i => fh t i • Z₂
  let T : τ → Coset n := fun t => th t • Z₃
  have hT : ∀ b t, IsGeneralPosition ![W b t 0, W b t 1, W b t 2, W b t 3, T t] := fun b t => by
    convert (hZ₃ (.inl (t, b))).comp
      (show Function.Injective ![(1 : Fin 5), 2, 3, 4, 0] by decide) using 1
    funext l
    fin_cases l <;> rfl
  have hF : ∀ b t (i : Fin 4), IsGeneralPosition
      ![W b t (i.succAbove 0), W b t (i.succAbove 1), W b t (i.succAbove 2), F t i, T t] :=
    fun b t i => by
      convert (hZ₃ (.inr (.inl ((t, i), b)))).comp
        (show Function.Injective ![(2 : Fin 5), 3, 4, 1, 0] by decide) using 1
      funext l
      fin_cases l <;> rfl
  have hE : ∀ b t (i : Fin 4) (j : Fin 3), IsGeneralPosition
      ![W b t (i.succAbove (j.succAbove 0)), W b t (i.succAbove (j.succAbove 1)),
        E t (i.succAbove ∘ j.succAbove), F t i, T t] := fun b t i j => by
    convert (hZ₃ (.inr (.inr (.inl ((t, i, j), b))))).comp
      (show Function.Injective ![(3 : Fin 5), 4, 2, 1, 0] by decide) using 1
    funext l
    fin_cases l <;> rfl
  -- the change at one flag
  have hflag : ∀ t (i : Fin 4) (j : Fin 3) (l : Fin 2),
      cosetClass ![W true t (i.succAbove (j.succAbove l)), E t (i.succAbove ∘ j.succAbove), F t i,
          T t] -
        cosetClass ![Q t (i.succAbove (j.succAbove l)), E t (i.succAbove ∘ j.succAbove), F t i,
          T t] =
      galleryTerm (Q t (i.succAbove (j.succAbove l)), Q' t (i.succAbove (j.succAbove l)))
          (E t (i.succAbove ∘ j.succAbove)) (T t) -
        galleryTerm (Q t (i.succAbove (j.succAbove l)), Q' t (i.succAbove (j.succAbove l)))
          (F t i) (T t) -
        galleryTerm (Q t (i.succAbove (j.succAbove l)), Q' t (i.succAbove (j.succAbove l)))
          (E t (i.succAbove ∘ j.succAbove)) (F t i) := by
    intro t i j l
    have key := cosetClass_galleryCoset hn
      (Q t (i.succAbove (j.succAbove l)), Q' t (i.succAbove (j.succAbove l)))
      (a := E t (i.succAbove ∘ j.succAbove)) (b := F t i) (c := T t) fun s hs => by
        convert (hZ₃ (.inr (.inr (.inr ⟨(t, i, j, l), s, hs⟩)))).comp
          (show Function.Injective ![(4 : Fin 5), 2, 1, 0] by decide) using 1
        funext m
        fin_cases m <;> rfl
    simp only [W, cond_true]
    linear_combination (norm := abel) key
  -- one tetrahedron
  have htet : ∀ t, cosetClass (W true t) - cosetClass (Q t) =
      ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • faceRemainder Z₁ Z₂
        (fun k => Q t (i.succAbove k)) (fun k => Q' t (i.succAbove k)) := by
    intro t
    have hd : flagSum (fun i j l =>
        cosetClass ![W true t (i.succAbove (j.succAbove l)), E t (i.succAbove ∘ j.succAbove),
            F t i, T t] -
          cosetClass ![Q t (i.succAbove (j.succAbove l)), E t (i.succAbove ∘ j.succAbove),
            F t i, T t]) =
        -∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • ∑ j : Fin 3, (-1 : ℤ) ^ (j : ℕ) •
          ∑ l : Fin 2, (-1 : ℤ) ^ (l : ℕ) •
            galleryTerm (Q t (i.succAbove (j.succAbove l)), Q' t (i.succAbove (j.succAbove l)))
              (E t (i.succAbove ∘ j.succAbove)) (F t i) := by
      simp only [flagSum, hflag, zsmul_sub, Finset.sum_sub_distrib]
      have he := sum_edge_eq_zero fun e => ∑ l : Fin 2, (-1 : ℤ) ^ (l : ℕ) •
        galleryTerm (Q t (e l), Q' t (e l)) (E t e) (T t)
      simp only [Function.comp_apply] at he
      rw [he, Finset.sum_eq_zero (f := fun i : Fin 4 => (-1 : ℤ) ^ (i : ℕ) • ∑ j : Fin 3,
          (-1 : ℤ) ^ (j : ℕ) • ∑ l : Fin 2, (-1 : ℤ) ^ (l : ℕ) •
            galleryTerm (Q t (i.succAbove (j.succAbove l)), Q' t (i.succAbove (j.succAbove l)))
              (F t i) (T t)) fun i _ => ?_]
      · simp
      · rw [sum_vertex_eq_zero fun k =>
          galleryTerm (Q t (i.succAbove k), Q' t (i.succAbove k)) (F t i) (T t), zsmul_zero]
    rw [flagSum_sub] at hd
    have h₀ := cosetClass_eq_sum_flags hn (hT false t) (hF false t) (hE false t)
    simp only [W, cond_false] at h₀
    rw [cosetClass_eq_sum_flags hn (hT true t) (hF true t) (hE true t), h₀]
    simp only [faceRemainder, zsmul_add, zsmul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    linear_combination (norm := skip) -(1 : ℤ) • hd
    simp only [W, E, F, fh, cond_true, Function.comp_apply]
    abel
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  simp only [← zsmul_sub, W, cond_true] at htet ⊢
  simp only [htet, Finset.smul_sum, smul_smul]
  rw [← Fintype.sum_prod_type' (f := fun t (i : Fin 4) => (ε t * (-1) ^ (i : ℕ)) •
    faceRemainder Z₁ Z₂ (fun k => Q t (i.succAbove k)) (fun k => Q' t (i.succAbove k)))]
  refine Finset.sum_involution (fun f _ => g.partner f) (fun f _ => ?_)
    (fun f _ hne he => hne ?_) (fun _ _ => Finset.mem_univ _) (fun f _ => g.partner_partner f)
  · obtain ⟨a, ha⟩ := hglue f
    rw [hsign f, funext fun k => (ha k).1, funext fun k => (ha k).2, neg_zsmul]
    rw [show (fun k => a • Q f.1 (f.2.succAbove k)) = a • fun k => Q f.1 (f.2.succAbove k) from rfl,
      show (fun k => a • Q' f.1 (f.2.succAbove k)) = a • fun k => Q' f.1 (f.2.succAbove k) from rfl,
      faceRemainder_smul hn Z₁ Z₂ (show IsGeneralPosition fun k => Q f.1 (f.2.succAbove k) from
        hsub false f.1 _ Fin.succAbove_right_injective), add_neg_cancel]
  · have := hsign f
    rw [he] at this
    rw [show ε f.1 * (-1) ^ (f.2 : ℕ) = 0 by omega, zero_zsmul]

end Global

/-! ### Decorated representations -/

namespace DecoratedRepresentation

variable {Y : Type u} [TopologicalSpace Y] {τ : Type v} {g : TetrahedralGluing τ}
  {ι : C(↥(g.idealVerticesᶜ), Y)} {y₀ : Y}

/-- The decoration at the ends of the galleries between two decorations. -/
def gallery (d d' : DecoratedRepresentation g ι y₀ n) (h : d'.rep = d.rep) :
    DecoratedRepresentation g ι y₀ n where
  rep := d.rep
  coset t ξ i := galleryCoset (d.coset t ξ i, d'.coset t ξ i)
  coset_crossing f ξ i hi := by rw [d.coset_crossing f ξ i hi, d'.coset_crossing f ξ i hi]
  coset_equivariant p t ξ i := by
    rw [d.coset_equivariant, d'.coset_equivariant, h]
    exact galleryCoset_smul (d.rep p) (d.coset t ξ i, d'.coset t ξ i)

/-- The decoration moved by an element. -/
def translate (d : DecoratedRepresentation g ι y₀ n) (a : SpecialLinearGroup (Fin n) ℂ) :
    DecoratedRepresentation g ι y₀ n where
  rep := (MulAut.conj a).toMonoidHom.comp d.rep
  coset t ξ i := a • d.coset t ξ i
  coset_crossing f ξ i hi := by rw [d.coset_crossing f ξ i hi]
  coset_equivariant p t ξ i := by
    rw [d.coset_equivariant]
    simp [MulAut.conj_apply, mul_smul]

/-- Two lifts of one tetrahedron differ by a loop. -/
lemma exists_translate_lift (t : τ) (ξ ξ' : Path.Homotopic.Quotient y₀ (ι (g.centre t))) :
    ∃ z : FundamentalGroup Y y₀, (FundamentalGroup.toPath z⁻¹).trans ξ = ξ' := by
  refine ⟨(FundamentalGroup.fromPath (ξ'.trans ξ.symm))⁻¹, ?_⟩
  simp only [inv_inv]
  show (ξ'.trans ξ.symm).trans ξ = ξ'
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

variable [Fintype τ] [PathConnectedSpace Y] {c c' ℓ ℓ' : τ → Index n → ℂ}

/-- **Independence of the decoration** for one representation. -/
theorem sum_simplexElement_eq_of_rep_eq (hn : 2 ≤ n) (hord : g.IsOrdered) (ε : τ → ℤ)
    (hsign : ∀ f : τ × Fin 4, ε (g.partner f).1 * (-1) ^ ((g.partner f).2 : ℕ) =
      -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    (d d' : DecoratedRepresentation g ι y₀ n) (hrep : d'.rep = d.rep)
    (hc : c ∈ variety g n) (hd : d.HasCoordinates c) (hℓ : IsLogarithm g c ℓ)
    (hc' : c' ∈ variety g n) (hd' : d'.HasCoordinates c') (hℓ' : IsLogarithm g c' ℓ') :
    ∑ t, ε t • simplexElement g hc hℓ t = ∑ t, ε t • simplexElement g hc' hℓ' t := by
  classical
  let ξ₀ : ∀ t, Path.Homotopic.Quotient y₀ (ι (g.centre t)) := fun t =>
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath y₀ (ι (g.centre t)))
  set δ : τ → Fin 4 → ℕ → ℂ := fun t i =>
    galleryScale (d.coset t (ξ₀ t) i, d'.coset t (ξ₀ t) i) with hδ
  have hne : ∀ {d : DecoratedRepresentation g ι y₀ n} {c}, c ∈ variety g n → d.HasCoordinates c →
      ∀ t ξ, IsGeneralPosition (d.coset t ξ) := fun hc hd t ξ =>
    quadGeneric_iff.1 (isGeneric_iff.1 (isGeneric_of_hasCoordinates hc hd) t ξ)
  set w := d.gallery d' hrep
  -- scaling
  have hscale : ∀ t (p : Fin 4 → ℕ), ∑ i, p i = n → cosetDet (d'.coset t (ξ₀ t)) p =
      (∏ i, ∏ j ∈ Finset.range (p i), δ t i j) * cosetDet (w.coset t (ξ₀ t)) p := by
    intro t p hp
    set q := w.coset t (ξ₀ t) with hq
    set q' := d'.coset t (ξ₀ t)
    have step : ∀ (r : Fin 4 → Coset n) i, r i = q i →
        cosetDet (Function.update r i (q' i)) p =
          (∏ j ∈ Finset.range (p i), δ t i j) * cosetDet r p := fun r i hr =>
      isScaled_galleryCoset (d.coset t (ξ₀ t) i, d'.coset t (ξ₀ t) i) r i p
        (hr.trans (show q i = galleryCoset (d.coset t (ξ₀ t) i, d'.coset t (ξ₀ t) i) from rfl)) hp
    have e : q' = Function.update (Function.update (Function.update (Function.update q 0 (q' 0))
        1 (q' 1)) 2 (q' 2)) 3 (q' 3) := funext fun i => by fin_cases i <;> simp
    conv_lhs => rw [e]
    rw [step _ 3 (by simp), step _ 2 (by simp), step _ 1 (by simp), step _ 0 rfl,
      Fin.prod_univ_four]
    ring
  have hδne : ∀ t i, ∀ j < n, δ t i j ≠ 0 := fun t i j hj hz => by
    have h := hscale t (Pi.single i n) (by simp)
    rw [cosetDet_single, cosetDet_single, mul_one, Finset.prod_eq_single i
      (fun l _ hl => by simp [hl]) (by simp), Pi.single_eq_same,
      Finset.prod_eq_zero (Finset.mem_range.2 hj) hz] at h
    exact one_ne_zero h
  have hgen : w.IsGeneric := isGeneric_iff.2 fun t ξ p hp hz => by
    have h := hscale t p hp
    rw [cosetDet_coset_congr (d := w) t (ξ₀ t) ξ hp, hz, mul_zero] at h
    exact (isGeneric_iff.1 (isGeneric_of_hasCoordinates hc' hd')) t (ξ₀ t) p hp h
  obtain ⟨c₁, hc₁, hw⟩ := exists_mem_variety hord hgen
  -- gluing
  have hglue : ∀ f : τ × Fin 4, ∃ a : SpecialLinearGroup (Fin n) ℂ, ∀ i, i ≠ f.2 →
      d.coset (g.partner f).1 (ξ₀ _) (g.vertexMap f i) = a • d.coset f.1 (ξ₀ _) i ∧
      d'.coset (g.partner f).1 (ξ₀ _) (g.vertexMap f i) = a • d'.coset f.1 (ξ₀ _) i := by
    intro f
    obtain ⟨z, hz⟩ := exists_translate_lift (g.partner f).1
      ((ξ₀ f.1).trans (Path.Homotopic.Quotient.mk ((g.crossing f).map ι.continuous)))
      (ξ₀ (g.partner f).1)
    refine ⟨d.rep z, fun i hi => ?_⟩
    rw [← hz, d.coset_equivariant, d'.coset_equivariant, hrep]
    exact ⟨congrArg _ (d.coset_crossing f _ i hi), congrArg _ (d'.coset_crossing f _ i hi)⟩
  -- the sums
  rw [d.sum_zsmul_simplexElement hn hord ε hsign hc hd hℓ ξ₀]
  have h1 := sum_cosetClass_galleryCoset (g := g) (fun t => d.coset t (ξ₀ t))
    (fun t => d'.coset t (ξ₀ t)) ε hn hsign (fun f => ?_) (fun t => hne hc hd t _)
    (fun t => hne hc₁ hw t (ξ₀ t))
  swap
  · obtain ⟨a, ha⟩ := hglue f
    refine ⟨a, fun k => ?_⟩
    rw [← vertexMap_succAbove g hord f k]
    exact ha _ (Fin.succAbove_ne _ _)
  have hℓ₀ : IsLogarithm g c₁ fun t p => Complex.log (c₁ t p) :=
    ⟨fun t p => Complex.exp_log (hc₁.2.1 t p),
      fun f p q hp hq => congrArg Complex.log (hc₁.2.2.1 f p q hp hq)⟩
  rw [← h1]
  refine (w.sum_zsmul_simplexElement hn hord ε hsign hc₁ hw hℓ₀ ξ₀).symm.trans ?_
  -- the scaled logarithms
  set D : τ → Index n → ℂ := fun t p =>
    ∑ i, ∑ j ∈ Finset.range (p.1 i), Complex.log (δ t i j) with hD
  have hℓ₁ : IsLogarithm g c' fun t p => Complex.log (c₁ t p) + D t p := by
    refine ⟨fun t p => ?_, fun f p q hp hq => ?_⟩
    · have hle : ∀ i, p.1 i ≤ n := fun i =>
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans p.2.1.le
      rw [Complex.exp_add, hℓ₀.1, hasCoordinates_iff.1 hw t (ξ₀ t) p,
        hasCoordinates_iff.1 hd' t (ξ₀ t) p, hscale t p.1 p.2.1, mul_comm, hD, Complex.exp_sum]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Complex.exp_sum]
      exact Finset.prod_congr rfl fun j hj =>
        Complex.exp_log (hδne t i j (lt_of_lt_of_le (Finset.mem_range.1 hj) (hle i)))
    · show Complex.log (c₁ f.1 p) + D f.1 p = _ + D (g.partner f).1 q
      rw [hc₁.2.2.1 f p q hp hq]
      congr 1
      obtain ⟨a, ha⟩ := hglue f
      simp only [hD]
      rw [← Equiv.sum_comp (g.vertexMap f)
        fun i => ∑ j ∈ Finset.range (q.1 i), Complex.log (δ (g.partner f).1 i j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases eq_or_ne i f.2 with rfl | hi
      · simp [hq, hp]
      · have : δ (g.partner f).1 (g.vertexMap f i) = δ f.1 i := by
          simp only [hδ, (ha i hi).1, (ha i hi).2]
          exact galleryScale_smul a (d.coset f.1 (ξ₀ _) i, d'.coset f.1 (ξ₀ _) i)
        rw [hq, this]
  rw [sum_simplexElement_eq_of_isLogarithm g ε hord hsign hc' hℓ' hℓ₁]
  refine Finset.sum_congr rfl fun t _ => congrArg _ (Finset.sum_congr rfl fun α _ => ?_)
  refine congrArg _ (congrArg (Finsupp.single · 1) (Subtype.ext (Prod.ext ?_ ?_)))
  all_goals
    simp only [flattening, hD, Fin.sum_univ_four, SubsimplexIndex.point]
    simp
    ring

/-- **Independence of the decoration** for conjugate representations. -/
theorem sum_simplexElement_eq_of_conj (hn : 2 ≤ n) (hord : g.IsOrdered) (ε : τ → ℤ)
    (hsign : ∀ f : τ × Fin 4, ε (g.partner f).1 * (-1) ^ ((g.partner f).2 : ℕ) =
      -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    (d d' : DecoratedRepresentation g ι y₀ n)
    (hconj : ∃ a, ∀ p, d'.rep p = a * d.rep p * a⁻¹)
    (hc : c ∈ variety g n) (hd : d.HasCoordinates c) (hℓ : IsLogarithm g c ℓ)
    (hc' : c' ∈ variety g n) (hd' : d'.HasCoordinates c') (hℓ' : IsLogarithm g c' ℓ') :
    ∑ t, ε t • simplexElement g hc hℓ t = ∑ t, ε t • simplexElement g hc' hℓ' t := by
  obtain ⟨a, ha⟩ := hconj
  refine sum_simplexElement_eq_of_rep_eq hn hord ε hsign (d.translate a) d'
    (MonoidHom.ext fun p => (ha p).trans (MulAut.conj_apply a _).symm) hc ?_ hℓ hc' hd' hℓ'
  refine hasCoordinates_iff.2 fun t ξ p => ?_
  show c t p = cosetDet (fun i => a • d.coset t ξ i) p.1
  rw [cosetDet_smul a p.2.1]
  exact hasCoordinates_iff.1 hd t ξ p

end DecoratedRepresentation

end Ptolemy

end
