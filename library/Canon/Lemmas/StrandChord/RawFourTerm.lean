/-
Four-term relations in terms of raw chord sets, and linear maps out of the algebra of chord
diagrams on strands.
-/
import Canon.Lemmas.RingTheory.RingQuotAddLift
import Canon.Lemmas.StrandChord.Cabling

/-!
# Four-term quadruples in raw coordinates

A four-term quadruple is described by a raw chord set, a chord of it and a point for the fixed
end of the moving chord.  Quadruples of this form are stable under stacking a diagram on top or
below, so a linear map on combinations of diagrams that respects them descends to the algebra of
chord diagrams (`ChordAlgebra.liftLinear`).
-/

namespace StrandChord

namespace Diagram

variable {ι : Type*} [DecidableEq ι]

/-- A diagram is the diagram of its chords in the coordinates of `addChord`. -/
theorem ofRaw_scaled (D : Diagram ι) :
    ofRaw (D.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2)))) = D := by
  rw [ofRaw_image D.isValid_chords (φ := fun z : ι × ℕ => (z.1, 4 * z.2 + 2)) (fun _ _ => rfl)
    (fun x _ y _ _ h => by simp only; omega), ofRaw_chords]

/-- The four diagrams got from a raw chord set `S` by adding a chord from the point `X` to the
place just below `P`, just above `P`, just below `Q`, just above `Q`, in this order. -/
def rawFourTerm (S : Finset (Sym2 (ι × ℕ))) (P Q X : ι × ℕ) : Fin 4 → Diagram ι :=
  ![ofRaw (insert s(X, (P.1, P.2 - 1)) S), ofRaw (insert s(X, (P.1, P.2 + 1)) S),
    ofRaw (insert s(X, (Q.1, Q.2 - 1)) S), ofRaw (insert s(X, (Q.1, Q.2 + 1)) S)]

/-- A quadruple of diagrams of a four-term relation, in raw coordinates: the heights of the
given end points are `2` modulo `4`, the fixed chord has the end points `P` and `Q`, and the
fixed end `X` of the moving chord has a height divisible by `4`. -/
def IsFourTermQuad (T : Fin 4 → Diagram ι) : Prop :=
  ∃ (S : Finset (Sym2 (ι × ℕ))) (P Q X : ι × ℕ), Raw.IsValid S ∧
    (∀ z ∈ Raw.points S, z.2 % 4 = 2) ∧ s(P, Q) ∈ S ∧ X.2 % 4 = 0 ∧ T = rawFourTerm S P Q X

/-- The four diagrams of a four-term relation form a four-term quadruple in raw coordinates. -/
theorem isFourTermQuad_fourTerm {D : Diagram ι} {p q : ι × ℕ} (hpq : s(p, q) ∈ D.chords)
    (r : ι × ℕ) : IsFourTermQuad (D.fourTerm p q r) :=
  ⟨D.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2))), (p.1, 4 * p.2 + 2),
    (q.1, 4 * q.2 + 2), (r.1, 4 * r.2), D.scaled_isValid, D.scaled_points_mod,
    Finset.mem_image.mpr ⟨s(p, q), hpq, rfl⟩, Nat.mul_mod_right 4 r.2, rfl⟩

/-- Adding to a valid raw chord set with heights `2` modulo `4` a chord whose end points have
heights `0` and odd modulo `4` gives a valid raw chord set. -/
theorem isValid_insert_of_mod {S : Finset (Sym2 (ι × ℕ))} (hS : Raw.IsValid S)
    (hmod : ∀ z ∈ Raw.points S, z.2 % 4 = 2) {X Y : ι × ℕ} (hX : X.2 % 4 = 0)
    (hY : Y.2 % 4 = 1 ∨ Y.2 % 4 = 3) : Raw.IsValid (insert s(X, Y) S) := by
  refine hS.insert ?_ ?_ ?_
  · rintro rfl
    omega
  · intro h
    have := hmod _ h
    omega
  · intro h
    have := hmod _ h
    omega

/-- Stacking a diagram on top of the diagram of a raw chord set with one more chord. -/
theorem mul_ofRaw_insert {S : Finset (Sym2 (ι × ℕ))} (E : Diagram ι) (N : ℕ)
    (c : Sym2 (ι × ℕ)) (hv : Raw.IsValid (insert c S))
    (hN : ∀ z ∈ Raw.points (insert c S), z.2 < N) :
    E * ofRaw (insert c S) =
      ofRaw (insert c (S ∪ (E.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2)))).image
        (Sym2.map (fun z : ι × ℕ => (z.1, z.2 + N))))) := by
  rw [← Finset.insert_union]
  have h := ofRaw_union_image_add E.scaled_isValid hv (fun _ => N) hN
  rw [h, ofRaw_scaled]

/-- Stacking the diagram of a raw chord set with one more chord on top of a diagram. -/
theorem ofRaw_insert_mul {S : Finset (Sym2 (ι × ℕ))} (E : Diagram ι) (N : ℕ)
    (c : Sym2 (ι × ℕ)) (hv : Raw.IsValid (insert c S))
    (hN : ∀ z ∈ Raw.points (E.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2)))),
      z.2 < N) :
    ofRaw (insert c S) * E =
      ofRaw (insert (Sym2.map (fun z : ι × ℕ => (z.1, z.2 + N)) c)
        (E.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2))) ∪
          S.image (Sym2.map (fun z : ι × ℕ => (z.1, z.2 + N))))) := by
  have h := ofRaw_union_image_add hv E.scaled_isValid (fun _ => N) hN
  rw [ofRaw_scaled, Finset.image_insert, Finset.union_insert] at h
  exact h.symm

omit [DecidableEq ι] in
/-- Raising all heights by the same amount is one-to-one. -/
theorem shift_injective (N : ℕ) : Function.Injective (fun z : ι × ℕ => (z.1, z.2 + N)) := by
  intro x y hxy
  have h1 : x.1 = y.1 := (Prod.mk.inj hxy).1
  have h2 : x.2 + N = y.2 + N := (Prod.mk.inj hxy).2
  exact Prod.ext h1 (Nat.add_right_cancel h2)

/-- A bound for the heights of the end points of a raw chord set. -/
theorem snd_le_sup {S : Finset (Sym2 (ι × ℕ))} {z : ι × ℕ} (hz : z ∈ Raw.points S) :
    z.2 ≤ (Raw.points S).sup Prod.snd :=
  Finset.le_sup (f := Prod.snd) hz

/-- Stacking a diagram on top of the diagrams of a four-term quadruple gives a four-term
quadruple. -/
theorem IsFourTermQuad.mul_left {T : Fin 4 → Diagram ι} (hT : IsFourTermQuad T) (E : Diagram ι) :
    IsFourTermQuad (fun k => E * T k) := by
  obtain ⟨S, P, Q, X, hS, hmod, hPQ, hX, rfl⟩ := hT
  have hP : P ∈ Raw.points S := Raw.mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_left P Q⟩
  have hQ : Q ∈ Raw.points S := Raw.mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_right P Q⟩
  have hPm := hmod P hP
  have hQm := hmod Q hQ
  set N := 4 * ((Raw.points S).sup Prod.snd + X.2 + 2) with hN
  set A := (E.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2)))).image
    (Sym2.map (fun z : ι × ℕ => (z.1, z.2 + N))) with hA
  have hAv : Raw.IsValid A := E.scaled_isValid.image (shift_injective N).injOn
  have hApts : ∀ z ∈ Raw.points A, N ≤ z.2 ∧ z.2 % 4 = 2 := by
    intro z hz
    rw [hA, Raw.points_image] at hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    have := E.scaled_points_mod y hy
    simp only
    omega
  have hdisj : Disjoint (Raw.points S) (Raw.points A) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    have h1 := snd_le_sup hz
    have h2 := (hApts z hz').1
    omega
  have hv' : Raw.IsValid (S ∪ A) := hS.union hAv hdisj
  have hmod' : ∀ z ∈ Raw.points (S ∪ A), z.2 % 4 = 2 := by
    intro z hz
    rw [Raw.points_union, Finset.mem_union] at hz
    rcases hz with hz | hz
    · exact hmod z hz
    · exact (hApts z hz).2
  have key : ∀ Y : ι × ℕ, (Y.2 % 4 = 1 ∨ Y.2 % 4 = 3) →
      Y.2 ≤ (Raw.points S).sup Prod.snd + 1 →
      E * ofRaw (insert s(X, Y) S) = ofRaw (insert s(X, Y) (S ∪ A)) := by
    intro Y hY hYle
    refine mul_ofRaw_insert E N _ (isValid_insert_of_mod hS hmod hX hY) ?_
    intro z hz
    rw [Raw.points_insert, Finset.mem_union, Sym2.mem_toFinset, Sym2.mem_iff] at hz
    rcases hz with (rfl | rfl) | hz
    · omega
    · omega
    · have := snd_le_sup hz
      omega
  have hPle := snd_le_sup hP
  have hQle := snd_le_sup hQ
  refine ⟨S ∪ A, P, Q, X, hv', hmod', Finset.mem_union_left _ hPQ, hX, ?_⟩
  funext k
  fin_cases k
  · exact key (P.1, P.2 - 1) (by simp only; omega) (by simp only; omega)
  · exact key (P.1, P.2 + 1) (by simp only; omega) (by simp only; omega)
  · exact key (Q.1, Q.2 - 1) (by simp only; omega) (by simp only; omega)
  · exact key (Q.1, Q.2 + 1) (by simp only; omega) (by simp only; omega)

/-- Stacking the diagrams of a four-term quadruple on top of a diagram gives a four-term
quadruple. -/
theorem IsFourTermQuad.mul_right {T : Fin 4 → Diagram ι} (hT : IsFourTermQuad T) (E : Diagram ι) :
    IsFourTermQuad (fun k => T k * E) := by
  obtain ⟨S, P, Q, X, hS, hmod, hPQ, hX, rfl⟩ := hT
  have hP : P ∈ Raw.points S := Raw.mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_left P Q⟩
  have hQ : Q ∈ Raw.points S := Raw.mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_right P Q⟩
  have hPm := hmod P hP
  have hQm := hmod Q hQ
  set B := E.chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2))) with hB
  set N := 4 * ((Raw.points B).sup Prod.snd + 1) with hN
  set A := S.image (Sym2.map (fun z : ι × ℕ => (z.1, z.2 + N))) with hA
  have hAv : Raw.IsValid A := hS.image (shift_injective N).injOn
  have hApts : ∀ z ∈ Raw.points A, N ≤ z.2 ∧ z.2 % 4 = 2 := by
    intro z hz
    rw [hA, Raw.points_image] at hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    have := hmod y hy
    simp only
    omega
  have hBN : ∀ z ∈ Raw.points B, z.2 < N := by
    intro z hz
    have := snd_le_sup hz
    omega
  have hdisj : Disjoint (Raw.points B) (Raw.points A) := by
    rw [Finset.disjoint_left]
    intro z hz hz'
    have h1 := hBN z hz
    have h2 := (hApts z hz').1
    omega
  have hv' : Raw.IsValid (B ∪ A) := E.scaled_isValid.union hAv hdisj
  have hmod' : ∀ z ∈ Raw.points (B ∪ A), z.2 % 4 = 2 := by
    intro z hz
    rw [Raw.points_union, Finset.mem_union] at hz
    rcases hz with hz | hz
    · exact E.scaled_points_mod z hz
    · exact (hApts z hz).2
  have key : ∀ Y : ι × ℕ, (Y.2 % 4 = 1 ∨ Y.2 % 4 = 3) →
      ofRaw (insert s(X, Y) S) * E =
        ofRaw (insert s((X.1, X.2 + N), (Y.1, Y.2 + N)) (B ∪ A)) := by
    intro Y hY
    exact ofRaw_insert_mul E N _ (isValid_insert_of_mod hS hmod hX hY) hBN
  have hPQ' : s((P.1, P.2 + N), (Q.1, Q.2 + N)) ∈ B ∪ A :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s(P, Q), hPQ, rfl⟩)
  refine ⟨B ∪ A, (P.1, P.2 + N), (Q.1, Q.2 + N), (X.1, X.2 + N), hv', hmod', hPQ', ?_, ?_⟩
  · simp only
    omega
  · funext k
    fin_cases k
    · have := key (P.1, P.2 - 1) (by simp only; omega)
      have e : P.2 - 1 + N = P.2 + N - 1 := by omega
      simp only [e] at this
      exact this
    · have := key (P.1, P.2 + 1) (by simp only; omega)
      have e : P.2 + 1 + N = P.2 + N + 1 := by omega
      simp only [e] at this
      exact this
    · have := key (Q.1, Q.2 - 1) (by simp only; omega)
      have e : Q.2 - 1 + N = Q.2 + N - 1 := by omega
      simp only [e] at this
      exact this
    · have := key (Q.1, Q.2 + 1) (by simp only; omega)
      have e : Q.2 + 1 + N = Q.2 + N + 1 := by omega
      simp only [e] at this
      exact this

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι]

/-- The four-term relation holds among the classes of the diagrams of a four-term quadruple in
raw coordinates. -/
theorem of_isFourTermQuad {T : Fin 4 → Diagram ι} (hT : IsFourTermQuad T) :
    of R ι (T 0) + of R ι (T 2) = of R ι (T 1) + of R ι (T 3) := by
  obtain ⟨S, P, Q, X, hS, hmod, hPQ, hX, rfl⟩ := hT
  have hP : (P.1, P.2) ∈ Raw.points S := Raw.mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_left P Q⟩
  have hQ : (Q.1, Q.2) ∈ Raw.points S := Raw.mem_points.mpr ⟨_, hPQ, Sym2.mem_mk_right P Q⟩
  have hPm := hmod _ hP
  have hQm := hmod _ hQ
  simp only at hPm hQm
  have hrank : s(Raw.rank (Raw.points S) P, Raw.rank (Raw.points S) Q) ∈ (ofRaw S).chords := by
    rw [chords_ofRaw_of_isValid hS]
    exact Raw.mem_normalize.mpr ⟨_, hPQ, rfl⟩
  have key := of_fourTerm R hrank (X.1, (Raw.rank (Raw.points S) X).2)
  have k0 : rawFourTerm S P Q X 0 = (ofRaw S).fourTerm (Raw.rank (Raw.points S) P)
      (Raw.rank (Raw.points S) Q) (X.1, (Raw.rank (Raw.points S) X).2) 0 := by
    have h := ofRaw_insert_eq_addChord hS hmod X.1 P.1 (H := X.2) (k := P.2) (K := P.2 - 1) hX hP
      (Or.inl (by omega))
    rw [show (P.2 - 1) % 4 = 1 by omega] at h
    exact h
  have k1 : rawFourTerm S P Q X 1 = (ofRaw S).fourTerm (Raw.rank (Raw.points S) P)
      (Raw.rank (Raw.points S) Q) (X.1, (Raw.rank (Raw.points S) X).2) 1 := by
    have h := ofRaw_insert_eq_addChord hS hmod X.1 P.1 (H := X.2) (k := P.2) (K := P.2 + 1) hX hP
      (Or.inr rfl)
    rw [show (P.2 + 1) % 4 = 3 by omega] at h
    exact h
  have k2 : rawFourTerm S P Q X 2 = (ofRaw S).fourTerm (Raw.rank (Raw.points S) P)
      (Raw.rank (Raw.points S) Q) (X.1, (Raw.rank (Raw.points S) X).2) 2 := by
    have h := ofRaw_insert_eq_addChord hS hmod X.1 Q.1 (H := X.2) (k := Q.2) (K := Q.2 - 1) hX hQ
      (Or.inl (by omega))
    rw [show (Q.2 - 1) % 4 = 1 by omega] at h
    exact h
  have k3 : rawFourTerm S P Q X 3 = (ofRaw S).fourTerm (Raw.rank (Raw.points S) P)
      (Raw.rank (Raw.points S) Q) (X.1, (Raw.rank (Raw.points S) X).2) 3 := by
    have h := ofRaw_insert_eq_addChord hS hmod X.1 Q.1 (H := X.2) (k := Q.2) (K := Q.2 + 1) hX hQ
      (Or.inr rfl)
    rw [show (Q.2 + 1) % 4 = 3 by omega] at h
    exact h
  rw [k0, k1, k2, k3]
  exact key

variable {V : Type*} [AddCommGroup V] [Module R V]

/-- The linear map on combinations of diagrams that extends a function on diagrams. -/
noncomputable def extendLinear (g : Diagram ι → V) : MonoidAlgebra R (Diagram ι) →ₗ[R] V :=
  (Finsupp.linearCombination R g).comp (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- The linear extension of a function on diagrams takes its value on a diagram. -/
theorem extendLinear_of (g : Diagram ι → V) (D : Diagram ι) :
    extendLinear R g (MonoidAlgebra.of R (Diagram ι) D) = g D := by
  simp [extendLinear, MonoidAlgebra.of]

/-- For a linear map `L` on combinations of diagrams, the identity `L (u * x * v) = L (u * y * v)`
for all `u`, `v` follows from the case where `u` and `v` are diagrams. -/
theorem map_mul_mul_eq_of_forall_of (L : MonoidAlgebra R (Diagram ι) →ₗ[R] V)
    {x y : MonoidAlgebra R (Diagram ι)}
    (h : ∀ E E' : Diagram ι, L (MonoidAlgebra.of R (Diagram ι) E * x *
        MonoidAlgebra.of R (Diagram ι) E') =
      L (MonoidAlgebra.of R (Diagram ι) E * y * MonoidAlgebra.of R (Diagram ι) E'))
    (u v : MonoidAlgebra R (Diagram ι)) : L (u * x * v) = L (u * y * v) := by
  induction u using MonoidAlgebra.induction_on with
  | of E =>
    induction v using MonoidAlgebra.induction_on with
    | of E' => exact h E E'
    | add v₁ v₂ h₁ h₂ => simp only [mul_add, map_add, h₁, h₂]
    | smul c v hv => simp only [mul_smul_comm, map_smul, hv]
  | add u₁ u₂ h₁ h₂ => simp only [add_mul, map_add, h₁, h₂]
  | smul c u hu => simp only [smul_mul_assoc, map_smul, hu]

/-- The linear extension of a function on diagrams that respects four-term quadruples is not
changed when a four-term relation is multiplied on both sides. -/
theorem extendLinear_mul_mul (g : Diagram ι → V)
    (hg : ∀ T : Fin 4 → Diagram ι, IsFourTermQuad T → g (T 0) + g (T 2) = g (T 1) + g (T 3))
    (u v x y : MonoidAlgebra R (Diagram ι)) (hxy : FourTermRel R ι x y) :
    extendLinear R g (u * x * v) = extendLinear R g (u * y * v) := by
  obtain ⟨D, p, q, r, hpq, rfl, rfl⟩ := hxy
  apply map_mul_mul_eq_of_forall_of
  intro E E'
  have hq := ((isFourTermQuad_fourTerm hpq r).mul_left E).mul_right E'
  have := hg _ hq
  simp only [mul_add, add_mul, ← map_mul, map_add, extendLinear_of]
  exact this

/-- The additive map out of the algebra of chord diagrams that is given on the classes of
diagrams by a function respecting the four-term quadruples. -/
noncomputable def liftAdd (g : Diagram ι → V)
    (hg : ∀ T : Fin 4 → Diagram ι, IsFourTermQuad T → g (T 0) + g (T 2) = g (T 1) + g (T 3)) :
    ChordAlgebra R ι →+ V :=
  RingQuot.addLift (FourTermRel R ι) (extendLinear R g).toAddMonoidHom
    (fun u v x y hxy => extendLinear_mul_mul R g hg u v x y hxy)

/-- The additive map given by a function on diagrams, on the class of a combination of
diagrams. -/
theorem liftAdd_mk (g : Diagram ι → V)
    (hg : ∀ T : Fin 4 → Diagram ι, IsFourTermQuad T → g (T 0) + g (T 2) = g (T 1) + g (T 3))
    (y : MonoidAlgebra R (Diagram ι)) : liftAdd R g hg (mk R ι y) = extendLinear R g y := by
  have h : mk R ι y = RingQuot.mkRingHom (FourTermRel R ι) y := by
    unfold mk
    rw [← RingQuot.mkAlgHom_coe R]
    rfl
  exact (congrArg (liftAdd R g hg) h).trans (RingQuot.addLift_mkRingHom _ _ _ y)

/-- The linear map out of the algebra of chord diagrams that is given on the classes of diagrams
by a function respecting the four-term quadruples. -/
noncomputable def liftLinear (g : Diagram ι → V)
    (hg : ∀ T : Fin 4 → Diagram ι, IsFourTermQuad T → g (T 0) + g (T 2) = g (T 1) + g (T 3)) :
    ChordAlgebra R ι →ₗ[R] V where
  toFun := liftAdd R g hg
  map_add' := map_add _
  map_smul' c x := by
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R (FourTermRel R ι) x
    have h : c • mk R ι y = mk R ι (c • y) := (map_smul (mk R ι) c y).symm
    show liftAdd R g hg (c • mk R ι y) = c • liftAdd R g hg (mk R ι y)
    rw [h, liftAdd_mk, liftAdd_mk, map_smul]

/-- The value on the class of a diagram of the linear map given by a function on diagrams. -/
theorem liftLinear_of (g : Diagram ι → V)
    (hg : ∀ T : Fin 4 → Diagram ι, IsFourTermQuad T → g (T 0) + g (T 2) = g (T 1) + g (T 3))
    (D : Diagram ι) : liftLinear R g hg (of R ι D) = g D :=
  (liftAdd_mk R g hg _).trans (extendLinear_of R g D)

end ChordAlgebra

end StrandChord
