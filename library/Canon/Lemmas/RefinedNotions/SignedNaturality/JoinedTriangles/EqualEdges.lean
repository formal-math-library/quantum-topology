/-
Classes of triangles with the same corners and equal jumps across one family.
-/
import Canon.Lemmas.FloerAnalysis.HS.TriangleDifference
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedPoints
import Canon.Lemmas.RefinedNotions.SignedNaturality.JoinedTriangles.Folding

/-!
# Triangles with equal edges

Two classes of triangles with the same corners have edges along the circles of three families.  When
the edges of one family turn equally often round its circles, the classes differ by a class of discs
at the opposite corner: the two triangles are glued along this edge.  For the second family this is
the third corner, and the reflection of the disc gives the first corner for the third family.

## Main results

* `RefinedNotions.SignedNaturality.exists_eq_spliceThird_of_hasJump`: equal edges of the second family.
* `RefinedNotions.SignedNaturality.exists_eq_spliceFirst_of_hasJump`: equal edges of the third family.
-/

open Complex Set Metric HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.ModelDisk
open FloerAnalysis
open scoped ComplexConjugate

noncomputable section

namespace RefinedNotions.SignedNaturality

section Reflection

variable {X : Type*} [TopologicalSpace X] {Ta Tb Tc : Set X} {x y v v' : X}

/-- The reflected class of triangles, whose first and third corners are exchanged. -/
def reflectTriangle : TriangleClass Ta Tb Tc x y v → TriangleClass Ta Tc Tb v y x :=
  Quot.map (fun u => ⟨u.1.comp conjDisk, HS.isWhitneyTriangle_comp_conjDisk u.2⟩)
    fun _ _ ⟨H⟩ => ⟨{ toFun := fun p => H (p.1, conjDisk p.2)
                      continuous_toFun := by fun_prop
                      map_zero_left := fun _ => H.apply_zero _
                      map_one_left := fun _ => H.apply_one _
                      prop' := fun r => HS.isWhitneyTriangle_comp_conjDisk (H.prop r) }⟩

/-- The reflection of the disc is an involution. -/
theorem comp_conjDisk_comp_conjDisk (u : C(closedBall (0 : ℂ) 1, X)) :
    (u.comp conjDisk).comp conjDisk = u :=
  ContinuousMap.ext fun z => congrArg u (Subtype.ext (by simp [coe_conjDisk]))

/-- So is that of classes. -/
theorem reflectTriangle_reflectTriangle (ψ : TriangleClass Ta Tb Tc x y v) :
    reflectTriangle (reflectTriangle ψ) = ψ := by
  induction ψ using Quot.ind with
  | mk u => exact congrArg (Quot.mk _) (Subtype.ext (comp_conjDisk_comp_conjDisk u.1))

/-- The reflection of a translation of varying length. -/
theorem discShiftFun_conj {f f' : ShiftProfile} (h : ∀ t, f'.toFun (-t) = -f.toFun t) (z : ℂ) :
    discShiftFun f' 1 (conj z) = conj (discShiftFun f 1 z) := by
  have e : discHeight (conj z) = -discHeight z := by
    simp [discHeight, neg_div]
  simp [discShiftFun, diskTranslationFun, e, h]

/-- The reflection of a map spliced at the standard outgoing neck is spliced at the standard
incoming neck. -/
theorem splice_comp_conjDisk {u w : C(closedBall (0 : ℂ) 1, X)}
    (h : u isOutgoingNeck_standard.pinch.node₁ = w isOutgoingNeck_standard.pinch.node₂)
    (h' : w.comp conjDisk (isIncomingNeck_standard.pinch 1 1).node₁ =
      u.comp conjDisk (isIncomingNeck_standard.pinch 1 1).node₂) :
    (isOutgoingNeck_standard.pinch.splice u w h).comp conjDisk =
      (isIncomingNeck_standard.pinch 1 1).splice (w.comp conjDisk) (u.comp conjDisk) h' := by
  ext z
  have key : ∀ {f f' : ShiftProfile}, (∀ t, f'.toFun (-t) = -f.toFun t) →
      discShift f 1 1 (conjDisk z) = conjDisk (discShift f' 1 1 z) := fun {f f'} h =>
    Subtype.ext <| by
      simpa [coe_discShift, coe_conjDisk] using
        (congrArg conj (discShiftFun_conj h (conj (z : ℂ)))).symm
  have hz : discHeight ((1 : Circle) * conj (z : ℂ)) = -discHeight ((1 : Circle) * (z : ℂ)) := by
    simp [discHeight, neg_div]
  change isOutgoingNeck_standard.pinch.splice u w h (conjDisk z) = _
  rcases le_total (discHeight ((1 : Circle) * (z : ℂ))) (-1 / 2) with hz' | hz'
  · rw [Pinch.splice_of_mem_upper
      (show 1 / 2 ≤ discHeight ((1 : Circle) * conj (z : ℂ)) by rw [hz]; linarith),
      Pinch.splice_of_mem_lower hz']
    exact congrArg w (key fun t =>
      congrArg (fun r => -(projIcc (0 : ℝ) 1 zero_le_one r : ℝ)) (by ring))
  · rw [Pinch.splice_of_mem_lower
      (show discHeight ((1 : Circle) * conj (z : ℂ)) ≤ 1 / 2 by rw [hz]; linarith),
      Pinch.splice_of_mem_upper hz']
    exact congrArg u (key fun t => (congrArg (fun r => (projIcc (0 : ℝ) 1 zero_le_one r : ℝ))
      (by ring)).trans (neg_neg _).symm)

/-- **The reflection of a splice at the third corner** is one at the first. -/
theorem exists_reflectTriangle_spliceThird (ψ : TriangleClass Ta Tb Tc x y v)
    (φ : WhitneyClass Ta Tc v v') : ∃ φ' : WhitneyClass Ta Tc v' v,
      reflectTriangle (spliceThird ψ φ) = spliceFirst φ' (reflectTriangle ψ) := by
  induction ψ using Quot.ind with
  | mk u =>
    induction φ using Quot.ind with
    | mk w =>
      have hw : IsWhitneyDisk Ta Tc v' v (w.1.comp conjDisk) := by
        obtain ⟨h₁, h₂, h₃, h₄⟩ := w.2
        refine ⟨fun z hz => h₂ _ ?_, fun z hz => h₁ _ ?_, fun z hz hr => h₃ _ ?_ ?_,
          fun z hz hr => h₄ _ ?_ ?_⟩ <;> simp [coe_conjDisk, *]
      exact ⟨Quot.mk _ ⟨_, hw⟩, congrArg (Quot.mk _) (Subtype.ext (splice_comp_conjDisk
        (isOutgoingNeck_standard.fits_third.eq_node (boundaryIn_triangleBoundary.2 u.2)
          (boundaryIn_discBoundary.2 w.2))
        (isIncomingNeck_standard.fits_first.eq_node (boundaryIn_discBoundary.2 hw)
          (boundaryIn_triangleBoundary.2 (HS.isWhitneyTriangle_comp_conjDisk u.2)))))⟩

end Reflection

section Families

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d}
  {ψ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v}
  {f f' : S → ℤ}

/-- Two classes of triangles with the same corners and equal jumps across the second family differ
by a class of discs at the third corner. -/
theorem exists_eq_spliceThird_of_hasJump (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hf : HS.IsTriangleMultiplicities a b c ψ f)
    (hf' : HS.IsTriangleMultiplicities a b c ψ' f')
    (hjump : ∀ k, ∃ t j, (∀ i, b k (Circle.exp t) ∉ range (a i)) ∧
      (∀ i, b k (Circle.exp t) ∉ range (c i)) ∧ HasJump f' (b k) t j ∧ HasJump f (b k) t j) :
    ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ c)) v v, ψ' = spliceThird ψ φ := by
  induction ψ using Quot.ind with
  | mk u =>
    induction ψ' using Quot.ind with
    | mk u' =>
      obtain ⟨w, hw, hhom, hedge⟩ :=
        HS.exists_matching_second ha hb hc u'.2 u.2 hf'.hasWindingAt hf.hasWindingAt hjump
      exact (triangleClass_mk_eq_mk_iff u'.2 hw).2 hhom ▸ exists_eq_spliceThird u.2 hw hedge

/-- The multiplicities of a reflected class. -/
theorem isTriangleMultiplicities_reflectTriangle (hf : HS.IsTriangleMultiplicities a b c ψ f) :
    HS.IsTriangleMultiplicities a c b (reflectTriangle ψ) (-f) := by
  induction ψ using Quot.ind with
  | mk u =>
    exact fun w h₁ h₂ h₃ => (isTriangleMultiplicity_mk_iff (a := range ∘ a) (b := range ∘ c)
      (c := range ∘ b) h₁ h₂ h₃ _).2 (HS.hasWindingAt_comp_conjDisk (hf.hasWindingAt w h₁ h₃ h₂))

/-- Two classes of triangles with the same corners and equal jumps across the third family differ
by a class of discs at the first corner. -/
theorem exists_eq_spliceFirst_of_hasJump (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hf : HS.IsTriangleMultiplicities a b c ψ f)
    (hf' : HS.IsTriangleMultiplicities a b c ψ' f')
    (hjump : ∀ k, ∃ t j, (∀ i, c k (Circle.exp t) ∉ range (a i)) ∧
      (∀ i, c k (Circle.exp t) ∉ range (b i)) ∧ HasJump f' (c k) t j ∧ HasJump f (c k) t j) :
    ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x x, ψ' = spliceFirst φ ψ := by
  obtain ⟨φ, hφ⟩ := exists_eq_spliceThird_of_hasJump ha hc hb
    (isTriangleMultiplicities_reflectTriangle hf) (isTriangleMultiplicities_reflectTriangle hf')
    fun k => by
      obtain ⟨t, j, h₁, h₂, h₃, h₄⟩ := hjump k
      exact ⟨t, -j, h₁, h₂, HS.hasJump_neg h₃, HS.hasJump_neg h₄⟩
  obtain ⟨φ', hφ'⟩ := exists_reflectTriangle_spliceThird (reflectTriangle ψ) φ
  exact ⟨φ', by rw [← reflectTriangle_reflectTriangle ψ', hφ, hφ', reflectTriangle_reflectTriangle]⟩

end Families

end RefinedNotions.SignedNaturality
