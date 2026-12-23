/-
The image of the quantum trace lies in the balanced part of the torus.
-/
import Canon.Lemmas.QuantumTrace.SLn.Assembly
import Canon.Lemmas.QuantumTrace.SLn.EndWordExponent
import Canon.Lemmas.QuantumTrace.SLn.TriangleFamily
import Canon.Lemmas.Skein.QuantumTorusLattice

/-!
# Balanced exponents

An exponent of the small vertices of a triangle is balanced if modulo `n` it is a combination of
the three barycentric coordinates; one of a surface if it is so on every face.  The values of the
corner arcs are balanced and products keep this, so the image of the trace that is built from an
evaluation of the half-plane lies in the subalgebra of the balanced monomials.

## Main results

* `SLnTriangle.exists_isSLnQuantumTrace_balanced`: such a quantum trace.
-/

open scoped Manifold ContDiff
open Surface SLnSkein SLnSkein.VectorCat Skein Skein.SLnTriangle Skein.SLnCounit Finset

noncomputable section

universe u v t

namespace SLnTriangle

variable {n : ℕ}

/-- The balanced exponents of a triangle: modulo `n` the combinations of the coordinates. -/
def balancedExponents (n : ℕ) : AddSubgroup (SmallVertex n → ℤ) where
  carrier := {K | ∃ c : Fin 3 → ℤ, ∀ b, (n : ℤ) ∣ K b - ∑ a, c a * (b.1 a : ℤ)}
  zero_mem' := ⟨0, fun b => by simp⟩
  add_mem' := by
    rintro K K' ⟨c, hc⟩ ⟨c', hc'⟩
    refine ⟨c + c', fun b => ?_⟩
    obtain ⟨d, hd⟩ := hc b
    obtain ⟨d', hd'⟩ := hc' b
    simp only [Fin.sum_univ_three, Pi.add_apply] at hd hd' ⊢
    exact ⟨d + d', by linear_combination hd + hd'⟩
  neg_mem' := by
    rintro K ⟨c, hc⟩
    refine ⟨-c, fun b => ?_⟩
    obtain ⟨d, hd⟩ := hc b
    simp only [Fin.sum_univ_three, Pi.neg_apply] at hd ⊢
    exact ⟨-d, by linear_combination -hd⟩

/-- The exponents of a transport path seen from a corner are balanced. -/
theorem pathExponents_balanced {I J : ℕ} (hI : I < 2 * n) (hJ : J < n) (a : Fin 3)
    {k : Point n → ℤ} (hk : k ∈ pathExponents n I J) :
    (fun b : SmallVertex n => k (cornerPoint a b)) ∈ balancedExponents n := by
  obtain ⟨χ, -, rfl⟩ := (mem_pathExponents_iff (by omega) hI hJ k).1 hk
  refine ⟨fun i => (if i = a then -1 else 0) +
    (if n ≤ I then (if i = a + 1 then -1 else 0) else 0), fun b => ?_⟩
  have h := coord_sum a b
  have hs : ∑ i, ((if i = a then (-1 : ℤ) else 0) +
      (if n ≤ I then (if i = a + 1 then (-1 : ℤ) else 0) else 0)) * (b.1 i : ℤ) =
      -(b.1 a : ℤ) + if n ≤ I then -(b.1 (a + 1) : ℤ) else 0 := by
    split_ifs <;> simp [add_mul, sum_add_distrib, ite_mul]
  have hc : ((n - (b.1 (a + 1) : ℕ) : ℕ) : ℤ) = (n : ℤ) - (b.1 (a + 1) : ℕ) := by omega
  have hh : ((b.1 a : ℕ) : ℤ) + (b.1 (a + 1) : ℕ) + (b.1 (a + 2) : ℕ) = n := by exact_mod_cast h
  rw [hs]
  simp only [regionExponent, cornerPoint, cornerPair, hc]
  clear hs hc h
  have aux : ∀ {P : Prop} {_ : Decidable P} {A B C : ℤ}, (n : ℤ) ∣ A + B + C →
      (n : ℤ) ∣ (if P then (n : ℤ) else 0) - A - B - C := fun {P} _ {A B C} hd => by
    rw [sub_sub, sub_sub, ← add_assoc]
    exact dvd_sub (by split_ifs <;> simp) hd
  refine aux ?_
  by_cases hI' : n ≤ I <;> simp only [hI', if_true, if_false] <;> exact ⟨0, by linarith⟩

section Family

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B] {w : Rˣ}
  {z : (SmallVertex n → ℤ) → B}

/-- The span of the balanced monomials. -/
def balancedSpan (z : (SmallVertex n → ℤ) → B) : Submodule R B :=
  Submodule.span R (z '' (balancedExponents n : Set (SmallVertex n → ℤ)))

/-- The balanced monomials span a subring. -/
theorem mul_mem_balancedSpan (hz : IsQuiverFamily n w z) {x y : B}
    (hx : x ∈ balancedSpan (R := R) z) (hy : y ∈ balancedSpan (R := R) z) :
    x * y ∈ balancedSpan (R := R) z := by
  have h := Submodule.mul_mem_mul hx hy
  rw [balancedSpan, Submodule.span_mul_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨K, hK, rfl⟩, _, ⟨K', hK', rfl⟩, rfl⟩
  show z K * z K' ∈ _
  rw [hz.map_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, add_mem hK hK', rfl⟩)

/-- The unit is balanced. -/
theorem one_mem_balancedSpan (hz : IsQuiverFamily n w z) : (1 : B) ∈ balancedSpan (R := R) z :=
  Submodule.subset_span ⟨0, zero_mem _, hz.map_zero⟩

/-- The arcs at the corners are balanced. -/
theorem cornerArcs_mem_balancedSpan (a : Fin 3) (x : Bool) (p q : Fin n) :
    firstCornerArcs z a x p q ∈ balancedSpan (R := R) z ∧
      lastCornerArcs z a x p q ∈ balancedSpan (R := R) z := by
  have key : ∀ (a : Fin 3) {I J : ℕ}, I < 2 * n → J < n →
      transportSum n (cornerFamily z a) I J ∈ balancedSpan (R := R) z := fun a I J hI hJ =>
    transportSum_mem_span _ _ _ fun k hk => ⟨_, pathExponents_balanced hI hJ a hk, rfl⟩
  have := p.2
  have := q.2
  cases x <;> exact ⟨key _ (by omega) (by omega), key _ (by omega) (by omega)⟩

/-- The transports of balanced arcs are balanced. -/
theorem wordTransport_mem_balancedSpan (hz : IsQuiverFamily n w z) {v : Rˣ}
    {T : Bool → Fin n → Fin n → B} (hT : ∀ x p q, T x p q ∈ balancedSpan (R := R) z) :
    ∀ (u : Word Bool) (p q), wordTransport v T u p q ∈ balancedSpan (R := R) z
  | .unit, _, _ => one_mem_balancedSpan hz
  | .gen x, p, q => hT x p q
  | .tensor l r, _, _ => mul_mem_balancedSpan hz (wordTransport_mem_balancedSpan hz hT r _ _)
      (wordTransport_mem_balancedSpan hz hT l _ _)

/-- The value at a triangle of balanced arcs is balanced. -/
theorem triangleValue_mem_balancedSpan (hz : IsQuiverFamily n w z) {v : Rˣ} {A M C : Word Bool}
    (G : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨.tensor A (.tensor M C)⟩) (a a' : Fin 3)
    (sA : ((vectorBraiding (R := R) n v).val A).ι) (sM : ((vectorBraiding (R := R) n v).val M).ι)
    (sC : ((vectorBraiding (R := R) n v).val C).ι) :
    triangleValue (firstCornerArcs z a) (lastCornerArcs z a') G sA sM sC ∈
      balancedSpan (R := R) z := by
  rw [triangleValue_eq_sum]
  refine sum_mem fun p _ => sum_mem fun r _ => sum_mem fun c' _ => sum_mem fun b' _ => ?_
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mul_mem_balancedSpan hz
    (wordTransport_mem_balancedSpan hz (fun x p q => (cornerArcs_mem_balancedSpan _ x p q).2) _ _ _)
    (wordTransport_mem_balancedSpan hz (fun x p q => (cornerArcs_mem_balancedSpan _ x p q).1) _ _ _)))

end Family

variable {R : Type*} [CommRing R] {D : Type u} [TopologicalSpace D]
  [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D] {E₀ : Type*}
  {F : Type*}

/-- The exponents of a surface that are balanced on every face. -/
def balancedLattice {S : Type*} [TopologicalSpace S] {E : Type*} (n : ℕ)
    (lam : IdealTriangulation S F E) : AddSubgroup (lam.smallVertices n → ℤ) :=
  ⨅ f, (balancedExponents n).comap
    (AddMonoidHom.mk' (fun a b => a (lam.smallVertex f b)) fun _ _ => rfl)

/-- An exponent is balanced exactly when it is so on every face. -/
theorem mem_balancedLattice {S : Type*} [TopologicalSpace S] {E : Type*}
    {lam : IdealTriangulation S F E} {a : lam.smallVertices n → ℤ} :
    a ∈ balancedLattice n lam ↔
      ∀ f, ∃ c : Fin 3 → ℤ, ∀ b, (n : ℤ) ∣ a (lam.smallVertex f b) - ∑ i, c i * (b.1 i : ℤ) := by
  simp only [balancedLattice, AddSubgroup.mem_iInf]
  rfl

/-- The image of a web of one triangle is balanced. -/
theorem triangleImage_mem_balanced (w : Rˣ) {τ : IdealTriangulation D Unit E₀}
    (hside : Function.Injective (τ.side ())) {o : Manifold.Orientation (𝓡∂ 2) D}
    {ι : D → EuclideanHalfSpace 2} (hι : IsBandModel o ι)
    {ε : StatedSLnSkein n halfPlaneOrientation R (w ^ n) →ₗ[R] R} (hε : IsEvaluation ε)
    (U : Skein.FramedWeb (𝓡∂ 2) D n) :
    let z := fun K => Skein.QuantumTorus.e w (τ.nForm n) (Skein.triangleExponent τ () K)
    hι.triangleImage ε (firstCornerArcs z 2) (lastCornerArcs z (2 + 2)) U ∈
      QuantumTorus.latticeSubalgebra w (τ.nForm n) (balancedLattice n τ).toAddSubmonoid := by
  have := τ.t2Space
  intro z
  have hsv : Function.Injective (τ.smallVertex (n := n) ()) := τ.smallVertex_injective hside
  have hz : IsQuiverFamily n w z :=
    isQuiverFamily_triangleExponent w τ () (fun g => Subsingleton.elim g ()) hsv
  obtain ⟨A, M, C, G, sA, sM, sC, -, -, -, hX⟩ := hι.isTriangleImage_triangleImage
    (T := firstCornerArcs z 2) (T' := lastCornerArcs z (2 + 2)) hε hι.isBandHeight_bandAngle U
  rw [hX, QuantumTorus.mem_latticeSubalgebra]
  have hle : balancedSpan (R := R) z ≤ Submodule.span R
      (QuantumTorus.e w (τ.nForm n) '' (balancedLattice n τ : Set (τ.smallVertices n → ℤ))) := by
    refine Submodule.span_mono ?_
    rintro _ ⟨K, hK, rfl⟩
    refine ⟨_, mem_balancedLattice.2 fun f => ?_, rfl⟩
    obtain ⟨c, hc⟩ := hK
    exact ⟨c, fun b => by rw [triangleExponent_smallVertex hsv]; exact hc b⟩
  exact hle (triangleValue_mem_balancedSpan hz G _ _ sA sM sC)

variable [Fintype F]

/-- The exponents of the faces that are balanced on every face. -/
def balancedFaces (n : ℕ) (F : Type*) : AddSubgroup (F × SmallVertex n → ℤ) :=
  ⨅ f, (balancedExponents n).comap
    (AddMonoidHom.mk' (fun x b => x (f, b)) fun _ _ => rfl)

/-- A product over the faces of balanced values is balanced. -/
theorem faceProd_mem_balanced {w : Rˣ} {o' : Manifold.Orientation (𝓡∂ 2) D}
    {τ : IdealTriangulation D Unit (Fin 3)}
    {φ₀ : StatedSLnSkein n o' R (w ^ n) →ₐ[R] FockGoncharovTorus R w τ n}
    (hφ : ∀ U, φ₀ (StatedSLnSkein.mk o' R (w ^ n) U) ∈
      QuantumTorus.latticeSubalgebra w (τ.nForm n) (balancedLattice n τ).toAddSubmonoid)
    (L : F → Skein.FramedWeb (𝓡∂ 2) D n) :
    faceProd φ₀ L ∈
      QuantumTorus.latticeSubalgebra w (faceForm n F) (balancedFaces n F).toAddSubmonoid := by
  refine Finset.noncommProd_induction _ _ _ _ (fun _ _ => mul_mem) (one_mem _) fun f _ => ?_
  refine Submodule.span_induction (p := fun x _ => ofTriangle τ () (fun _ => rfl) w f x ∈
    QuantumTorus.latticeSubalgebra w (faceForm n F) (balancedFaces n F).toAddSubmonoid)
    ?_ ?_ ?_ ?_ (QuantumTorus.mem_latticeSubalgebra.1 (hφ (L f)))
  · rintro _ ⟨a, ha, rfl⟩
    rw [ofTriangle_e]
    refine QuantumTorus.e_mem_latticeSubalgebra ?_
    simp only [balancedFaces, AddSubgroup.mem_toAddSubmonoid, AddSubgroup.mem_iInf]
    intro g
    show (fun b => singleFace f (fun b' => a (τ.smallVertex () b')) (g, b)) ∈ balancedExponents n
    by_cases hg : g = f
    · subst hg
      simp only [singleFace_self]
      exact mem_balancedLattice.1 ha ()
    · simp only [singleFace_of_ne hg]
      exact zero_mem _
  · rw [map_zero]; exact zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro r x _ hx; rw [map_smul]; exact Subalgebra.smul_mem _ hx r

/-- What becomes balanced on the faces is balanced on the surface. -/
theorem mem_balanced_of_toFaceTorus {S : Type*} [TopologicalSpace S] {E : Type*}
    {lam : IdealTriangulation S F E} {w : Rˣ} {x : FockGoncharovTorus R w lam n}
    (hx : toFaceTorus n lam w x ∈
      QuantumTorus.latticeSubalgebra w (faceForm n F) (balancedFaces n F).toAddSubmonoid) :
    x ∈ QuantumTorus.latticeSubalgebra w (lam.nForm n) (balancedLattice n lam).toAddSubmonoid := by
  classical
  rw [QuantumTorus.mem_latticeSubalgebra_iff_coeff] at hx ⊢
  rw [toFaceTorus, QuantumTorus.coeff_map,
    Finsupp.mem_supported] at hx
  rw [Finsupp.mem_supported]
  intro a ha
  have h := hx (show faceExponent n lam a ∈ _ by
    rw [Finset.mem_coe, Finsupp.mem_support_iff,
      Finsupp.mapDomain_apply (faceExponent_injective lam)]
    exact Finsupp.mem_support_iff.1 ha)
  simp only [balancedFaces, SetLike.mem_coe, AddSubgroup.mem_toAddSubmonoid,
    AddSubgroup.mem_iInf] at h
  exact mem_balancedLattice.2 fun f => h f

/-- **A quantum trace with balanced image.** -/
theorem exists_isSLnQuantumTrace_balanced (hn : 2 ≤ n) (w : Rˣ)
    (hsplit : ∀ (S S₀ : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
      [IsManifold (𝓡∂ 2) ∞ S₀] (o : Manifold.Orientation (𝓡∂ 2) S)
      (o₀ : Manifold.Orientation (𝓡∂ 2) S₀) (a b : Set S₀) (pr : S₀ → S),
      IsEdgeGluing o₀ o a b pr →
      ∃ θ : Skein.StatedSLnSkein n o R (w ^ n) →ₐ[R] Skein.StatedSLnSkein n o₀ R (w ^ n),
        Skein.StatedSLnSkein.IsSplittingHom a b pr θ)
    {ε : StatedSLnSkein n halfPlaneOrientation R (w ^ n) →ₗ[R] R} (hε : IsEvaluation ε)
    (hbal : ∀ W L G, IsEndWord W L → IsValue ε W L G → ∀ j, mat G PUnit.unit j ≠ 0 →
      ∃ c : ℤ, ∀ l, signCount (w ^ n) (L.map Prod.snd) j l = c) :
    ∃ Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (Skein.StatedSLnSkein n o R (w ^ n) →ₐ[R] Skein.FockGoncharovTorus R w lam n),
      Skein.IsSLnQuantumTrace n w Tr ∧
        ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
          [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) (F : Type v) (E : Type t)
          [Fintype F] (lam : IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o) x,
          Tr S o F E lam h x ∈
            Submodule.span R (QuantumTorus.e w (lam.nForm n) '' {a | ∀ f, ∃ c : Fin 3 → ℤ,
              ∀ b, (n : ℤ) ∣ a (lam.smallVertex f b) - ∑ i, c i * (b.1 i : ℤ)}) := by
  obtain ⟨ι, hι, φ₀, hband, hmk, hφ⟩ := exists_isSLnTriangleMap.{u} hn w hε
  let τ := ModelTriangle.triangulation.{u}
  have := τ.t2Space
  have hside : Function.Injective (τ.side ()) := fun k l h => h
  have hhom : IsTriangleHomogeneous φ₀ := fun U nC nE c e s hp hf _ hs => by
    rw [hmk U]
    exact triangleImage_mem_span hι hside hband hε hbal U hp hf hs
  obtain ⟨Tr, hTr, hcut⟩ :=
    exists_isSLnQuantumTrace (by omega) ModelTriangle.isSmooth_triangulation hφ hhom hsplit
  refine ⟨Tr, hTr, fun S _ _ _ o F E _ lam h x => ?_⟩
  obtain ⟨χ, -, hχ⟩ := hcut S o F E lam h
  suffices hx : Tr S o F E lam h x ∈
      QuantumTorus.latticeSubalgebra w (lam.nForm n) (balancedLattice n lam).toAddSubmonoid by
    refine Submodule.span_mono (Set.image_mono ?_) (QuantumTorus.mem_latticeSubalgebra.1 hx)
    exact fun a ha => mem_balancedLattice.1 ha
  have hx : x ∈ Submodule.span R (Set.range (StatedSLnSkein.mk o R (w ^ n))) := by
    rw [StatedSLnSkein.span_range_mk]; trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨W, rfl⟩
    obtain ⟨W', hi, hW'⟩ := h.exists_isotopic_isTransverse W
    refine mem_balanced_of_toFaceTorus ?_
    rw [Skein.StatedSLnSkein.mk_eq_of_isotopic hi]
    have := hχ W' hW'
    rw [AlgHom.comp_apply] at this
    rw [this]
    refine finsum_mem_induction (fun y => y ∈ QuantumTorus.latticeSubalgebra w (faceForm n F)
      (balancedFaces n F).toAddSubmonoid) (zero_mem _) (fun _ _ => add_mem) fun L _ => ?_
    exact faceProd_mem_balanced
      (fun U => by rw [hmk U]; exact triangleImage_mem_balanced w hside hι hε U) L
  · rw [map_zero]; exact zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro r x _ hx; rw [map_smul]; exact Subalgebra.smul_mem _ hx r

end SLnTriangle

end
