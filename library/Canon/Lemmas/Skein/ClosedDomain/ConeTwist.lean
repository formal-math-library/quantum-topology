/-
The twists about the curves of a pants pattern carry finitely many classes of multicurves into
the cone of the pattern.
-/
import Canon.Lemmas.Skein.ClosedDomain.ConeReach
import Canon.Lemmas.Skein.ClosedDomain.Twist
import Canon.Lemmas.Skein.ClosedDomain.TwistReach
import Canon.Lemmas.Surface.NormalRealisation.Exists

/-!
# Reaching the cone of a pants pattern by twists

Let the closed surface `S` be triangulated by the closed triangles of a pants pattern `Q`, with
one vertex on every pants curve.  The twist about a pants curve, realised next to its push-off
into the pair of pants of the colour `false`, acts on the subsets in normal position in which no
arc cuts off the corner `1` of the hole triangle at this port: it adds to the edge numbers those
of the push-off, as often as the subset meets the curve
(`Skein.exists_curveClass_image_eq_of_twist`).  No push-off has an arc around the corner `1` of
a hole triangle or a point on a loop, so a composite of twists acts in the same way on the
subsets in normal position in which no arc cuts off these corners in the pairs of pants of the
colour `false`.  Every smooth multicurve has a lift of least weight of this kind
(`Surface.IsSmoothClosedTriangulation.exists_isNormalCurve_forall_hole_eq_zero`), and
sufficiently many twists about all the curves carry it into the cone of the pattern
(`Surface.IsSmoothClosedTriangulation.exists_forall_exists_isNormalCurve_mem_coneVectors`).  So
every finite set of isotopy classes of smooth multicurves is carried into the cone by one
diffeomorphism of `S`, hence by an automorphism of the skein algebra.

## Main statements

* `Skein.curveClass_image_image_val_eq`: a diffeomorphism keeps the equality of the classes of
  images of normal curves.
* `Skein.exists_diffeo_forall_curveClass_eq_of_list`: the action of a list of twists on the
  subsets in normal position.
* `Skein.exists_diffeo_forall_mem_coneVectors`: one diffeomorphism carries finitely many
  isotopy classes of smooth multicurves into the cone, for every ring and parameter.
* `Skein.SkeinAlgebra.exists_algEquiv_forall_mem_coneVectors`: the automorphism of the skein
  algebra which carries finitely many isotopy classes of smooth multicurves into the cone.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set Sum Surface

universe w

namespace Surface.PantsPattern

variable {P Γ : Type*} (Q : PantsPattern P Γ)

/-- The push-off of a curve has no arc around the corner `1` of a hole triangle. -/
theorem localPushOff_inr_one :
    ∀ (c : Bool) (j l : Fin 3), localPushOff c j (inr l) 1 = 0 := by
  decide

/-- The push-off of a curve has no arc around the corner `1` of a hole triangle. -/
theorem pushOffCorners_inr_one (p : P) (j : Fin 3) (q : P) (l : Fin 3) :
    Q.pushOffCorners p j (q, inr l) 1 = 0 := by
  unfold pushOffCorners
  split_ifs
  · exact localPushOff_inr_one _ _ _
  · rfl

end Surface.PantsPattern

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

section General

variable {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S} {U : Opens S}
  {lam : IdealTriangulation U F E}

/-- An orientation-preserving diffeomorphism `f` of the surface keeps the equality of the
classes of the image of a subset in normal position under a diffeomorphism `g` and of a subset
in normal position. -/
theorem curveClass_image_image_val_eq {P P' : Set S} {f g : S ≃ₜ S} (hf : f ∈ diffeoGroup o P)
    (hg : g ∈ diffeoGroup o P') (R : Type*) [CommRing R] (A : Rˣ) {C C' : Set U}
    {k k' : E → ℤ} (hC : lam.IsNormalCurve C k) (hC' : lam.IsNormalCurve C' k')
    (h : curveClass o R A (g '' (Subtype.val '' C : Set S)) =
      curveClass o R A (Subtype.val '' C')) :
    curveClass o R A (f '' (g '' (Subtype.val '' C : Set S))) =
      curveClass o R A (f '' (Subtype.val '' C' : Set S)) := by
  obtain ⟨n, γ, hγ, rfl, -⟩ := hC
  obtain ⟨n', γ', hγ', rfl, -⟩ := hC'
  have hS : IsCurveSystem fun i t => (γ i t : S) := hγ.toIsCurveSystem.coe_opens
  have hS' : IsCurveSystem fun i t => (γ' i t : S) := hγ'.toIsCurveSystem.coe_opens
  obtain ⟨e, he⟩ := SkeinAlgebra.exists_algEquiv_curveClass_image (R := R) (A := A) hf
  have h1 : g '' (Subtype.val '' ⋃ i, range (γ i) : Set S) =
      ⋃ i, g '' range fun t => (γ i t : S) := by
    rw [image_val_iUnion_range, image_iUnion]
  rw [h1] at h ⊢
  rw [image_val_iUnion_range] at h ⊢
  have e1 := he n (fun i => g '' range fun t => (γ i t : S))
    (fun i => (hS.isSmoothSimpleClosedCurve i).image
      (⟨g.toEquiv, hg.1.1.1, hg.1.1.2.1⟩ : S ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S))
    (fun i j hij => (disjoint_image_iff g.injective).2 (hS.pairwise_disjoint_range hij))
  have e2 := he n' (fun i => range fun t => (γ' i t : S)) hS'.isSmoothSimpleClosedCurve
    hS'.pairwise_disjoint_range
  rw [← e1, ← e2, h]

end General

section Pants

variable [BoundarylessManifold (𝓡∂ 2) S] {P Γ : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {V : Set S} {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
  {U : Opens S} {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
  {Q : PantsPattern P Γ}

/-- The push-offs of the pants curves have no points on the loops. -/
theorem sum_map_smul_pushOffNumbers_inl (pf : Γ → P) (jf : Γ → Fin 3) (a : Γ → ℤ) (l : List Γ)
    (c : Γ) :
    (l.map fun c' => a c' • (PantsPattern.pushOffNumbers (pf c') (jf c') :
      Γ ⊕ P × Fin 3 × Bool → ℤ)).sum (inl c) = 0 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons, Pi.add_apply, ih, Pi.smul_apply, add_zero]
    exact smul_zero _

/-- **A list of twists.**  Let `T` be a triangulation of the oriented surface `S` without
boundary by a pants pattern `Q` and `lam` its restriction to the complement `U` of the vertices,
a smooth ideal triangulation, and let `pf c`, `jf c` be a pair of pants of the colour `false`
and its port on the pants curve `c`.  For every list of pants curves some diffeomorphism of `S`
carries the subsets in normal position, in which no arc cuts off a first corner of a pair of
pants of the colour `false`, to subsets with the class of subsets in normal position of the
same kind whose edge numbers are larger by the numbers of the push-offs of the curves of the
list, each once for every point on its loop. -/
theorem exists_diffeo_forall_curveClass_eq_of_list
    (hST : IsSmoothClosedTriangulation o T lam) (hQ : T.side = Q.side) (pf : Γ → P)
    (jf : Γ → Fin 3) (hpf : ∀ c, Q.colour (pf c) = false ∧ Q.curve (pf c) (jf c) = c)
    (l : List Γ) :
    ∃ f : S ≃ₜ S, f ∈ diffeoGroup o V ∧
      ∀ (C : Set U) (k : Γ ⊕ P × Fin 3 × Bool → ℤ) (x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ),
        lam.IsNormalCurve C k → (∀ g i, k (lam.side g i) = x g i + x g (i + 1)) →
        (∀ p j, Q.colour p = false → x (p, inr j) 1 = 0) →
        ∃ (C' : Set U) (x' : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ),
          lam.IsNormalCurve C'
            (k + (l.map fun c => k (inl c) • PantsPattern.pushOffNumbers (pf c) (jf c)).sum) ∧
          (∀ g i, (k + (l.map fun c => k (inl c) • PantsPattern.pushOffNumbers (pf c) (jf c)).sum :
            Γ ⊕ P × Fin 3 × Bool → ℤ) (lam.side g i) = x' g i + x' g (i + 1)) ∧
          (∀ p j, Q.colour p = false → x' (p, inr j) 1 = 0) ∧
          ∀ (R : Type w) [CommRing R] (A : Rˣ),
            curveClass o R A (f '' (Subtype.val '' C : Set S)) =
              curveClass o R A (Subtype.val '' C') := by
  have hside : lam.side = Q.side := hST.side_eq.trans hQ
  induction l with
  | nil =>
    refine ⟨1, one_mem _, fun C k x hC hx h0 => ⟨C, x, ?_, ?_, h0, fun R _ A => ?_⟩⟩
    · rw [List.map_nil, List.sum_nil, add_zero]
      exact hC
    · rw [List.map_nil, List.sum_nil, add_zero]
      exact hx
    · rw [show (⇑(1 : S ≃ₜ S)) = id from rfl, image_id]
  | cons c l ih =>
    obtain ⟨f, hf, ih⟩ := ih
    obtain ⟨Ψ, hΨm, hΨ⟩ := exists_curveClass_image_eq_of_twist hST hQ (pf c) (jf c)
    refine ⟨Ψ * f, mul_mem hΨm hf, fun C k x hC hx h0 => ?_⟩
    obtain ⟨C₁, x₁, hC₁, hx₁, h0₁, hcl₁⟩ := ih C k x hC hx h0
    -- the number of points on the loop of `c`
    have hloop : (k + (l.map fun c => k (inl c) • PantsPattern.pushOffNumbers (pf c) (jf c)).sum :
        Γ ⊕ P × Fin 3 × Bool → ℤ) (inl c) = k (inl c) := by
      rw [Pi.add_apply, sum_map_smul_pushOffNumbers_inl, add_zero]
    have hn : (x₁ (pf c, inr (jf c)) 2 : ℤ) = k (inl c) := by
      have h1 := hx₁ (pf c, inr (jf c)) 1
      have h2 : lam.side (pf c, inr (jf c)) 1 = inl c := by
        rw [hside]
        simp [PantsPattern.side, (hpf c).2]
      rw [h2, hloop, h0₁ _ _ (hpf c).1] at h1
      rw [h1]
      simp
    have hk : (k + ((c :: l).map fun c =>
        k (inl c) • PantsPattern.pushOffNumbers (pf c) (jf c)).sum :
          Γ ⊕ P × Fin 3 × Bool → ℤ) =
        (k + (l.map fun c => k (inl c) • PantsPattern.pushOffNumbers (pf c) (jf c)).sum) +
          (k + (l.map fun c => k (inl c) • PantsPattern.pushOffNumbers (pf c) (jf c)).sum :
            Γ ⊕ P × Fin 3 × Bool → ℤ) (inl (Q.curve (pf c) (jf c))) •
              PantsPattern.pushOffNumbers (pf c) (jf c) := by
      rw [(hpf c).2, hloop, List.map_cons, List.sum_cons]
      abel
    have hx' : ∀ g i, (k + ((c :: l).map fun c =>
        k (inl c) • PantsPattern.pushOffNumbers (pf c) (jf c)).sum :
          Γ ⊕ P × Fin 3 × Bool → ℤ) (lam.side g i) =
        ((x₁ g i + x₁ (pf c, inr (jf c)) 2 * Q.pushOffCorners (pf c) (jf c) g i : ℕ) : ℤ) +
          (x₁ g (i + 1) + x₁ (pf c, inr (jf c)) 2 * Q.pushOffCorners (pf c) (jf c) g (i + 1) :
            ℕ) := fun g i => by
      rw [hk, Pi.add_apply, Pi.smul_apply, smul_eq_mul, (hpf c).2, hloop, hx₁, hside,
        Q.pushOffNumbers_side, ← hn]
      push_cast
      ring
    obtain ⟨C₂, hC₂⟩ := IdealTriangulation.exists_isNormalCurve_of_cornerNumbers hST.isSmooth
      (fun g i => x₁ g i + x₁ (pf c, inr (jf c)) 2 * Q.pushOffCorners (pf c) (jf c) g i) hx'
    refine ⟨C₂, _, hC₂, hx', fun p j hp => ?_, fun R _ A => ?_⟩
    · rw [h0₁ p j hp, Q.pushOffCorners_inr_one, mul_zero, add_zero]
    · have h1 : (⇑(Ψ * f)) '' (Subtype.val '' C : Set S) = Ψ '' (f '' (Subtype.val '' C)) :=
        (image_image (⇑Ψ) (⇑f) _).symm
      rw [h1]
      exact (curveClass_image_image_val_eq hΨm hf R A hC hC₁ (hcl₁ R A)).trans
        (hΨ R A C₁ C₂ _ _ x₁ hC₁ hx₁ (h0₁ _ _ (hpf c).1) hC₂ hk)

variable [Fintype P] [Fintype Γ]

/-- **Twists carry finitely many classes into the cone.**  Let `T` be a triangulation of the
oriented surface `S` without boundary by a pants pattern `Q` and `lam` its restriction to the
complement `U` of the vertices, a smooth ideal triangulation.  Every finite set of isotopy
classes of smooth multicurves of `S` is carried by one diffeomorphism of `S`, which preserves
the orientation and the set of vertices, to subsets which have, for every ring and parameter,
the class of a subset in normal position with edge numbers in the cone: a composite of powers
of the twists about the pants curves. -/
theorem exists_diffeo_forall_mem_coneVectors
    (hST : IsSmoothClosedTriangulation o T lam) (hQ : T.side = Q.side)
    (s : Finset (SmoothMulticurveClass S)) :
    ∃ f : S ≃ₜ S, f ∈ diffeoGroup o V ∧ ∀ c ∈ s, ∀ C ∈ c,
      ∃ (C' : Set U) (k : Γ ⊕ P × Fin 3 × Bool → ℤ), lam.IsNormalCurve C' k ∧
        k ∈ Q.coneVectors ∧ ∀ (R : Type w) [CommRing R] (A : Rˣ),
          curveClass o R A (f '' C) = curveClass o R A (Subtype.val '' C' : Set S) := by
  classical
  -- the port of every pants curve in its pair of pants of the colour `false`
  choose pf jf hpf using fun c => Q.exists_curve_eq c false
  -- a lift of least weight of every class, and its threshold
  have key : ∀ c : SmoothMulticurveClass S, ∃ (C₀ : Set S) (C₁ : Set U)
      (k₁ : Γ ⊕ P × Fin 3 × Bool → ℤ) (x₁ : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ) (R₀ : ℕ), C₀ ∈ c ∧
      lam.IsNormalCurve C₁ k₁ ∧ (∀ f l, k₁ (lam.side f l) = x₁ f l + x₁ f (l + 1)) ∧
      (∀ p j, Q.colour p = false → x₁ (p, inr j) 1 = 0) ∧
      SmoothIsotopic C₀ (Subtype.val '' C₁ : Set S) ∧
      ∀ z : Γ → ℕ, (∀ c, R₀ ≤ z c) → ∀ C' : Set U,
        lam.IsNormalCurve C'
          (k₁ + ∑ c, (z c * k₁ (inl c)) • PantsPattern.pushOffNumbers (pf c) (jf c)) →
        ∃ (C'' : Set U) (k'' : Γ ⊕ P × Fin 3 × Bool → ℤ), lam.IsNormalCurve C'' k'' ∧
          k'' ∈ Q.coneVectors ∧ ∀ (R : Type w) [CommRing R] (A : Rˣ),
            curveClass o R A (Subtype.val '' C' : Set S) =
              curveClass o R A (Subtype.val '' C'') := fun c => by
    obtain ⟨C₀, hC₀⟩ := c.exists_mem
    obtain ⟨C₁, k₁, x₁, hC₁, hx₁, h0, hmc, hiso, hmin⟩ :=
      hST.exists_isNormalCurve_forall_hole_eq_zero hQ
        (SmoothMulticurveClass.isSmoothMulticurve_of_mem hC₀)
    obtain ⟨R₀, hR₀⟩ :=
      hST.exists_forall_exists_isNormalCurve_mem_coneVectors hQ hC₁ hx₁ h0 hmc hmin pf jf hpf
    exact ⟨C₀, C₁, k₁, x₁, R₀, hC₀, hC₁, hx₁, h0, hiso, hR₀⟩
  choose C₀ C₁ k₁ x₁ R₀ hC₀ hC₁ hx₁ h0 hiso hR₀ using key
  obtain ⟨f, hf, hfl⟩ := exists_diffeo_forall_curveClass_eq_of_list hST hQ pf jf hpf
    (List.replicate (s.sup R₀) Finset.univ.toList).flatten
  refine ⟨f, hf, fun c hc C hC => ?_⟩
  obtain ⟨C', x', hC', -, -, hcl⟩ := hfl (C₁ c) (k₁ c) (x₁ c) (hC₁ c) (hx₁ c) (h0 c)
  have hsum : ((List.replicate (s.sup R₀) Finset.univ.toList).flatten.map fun c' =>
      k₁ c (inl c') • (PantsPattern.pushOffNumbers (pf c') (jf c') :
        Γ ⊕ P × Fin 3 × Bool → ℤ)).sum =
      ∑ c', (((fun _ : Γ => s.sup R₀) c' : ℕ) * k₁ c (inl c')) •
        PantsPattern.pushOffNumbers (pf c') (jf c') := by
    rw [List.map_flatten, List.sum_flatten, List.map_map, List.map_replicate,
      List.sum_replicate, Function.comp_apply, Finset.sum_map_toList, Finset.smul_sum]
    exact Finset.sum_congr rfl fun c' _ => by rw [mul_smul, natCast_zsmul]
  rw [hsum] at hC'
  obtain ⟨C'', k'', hC'', hk'', hcl'⟩ :=
    hR₀ c (fun _ => s.sup R₀) (fun _ => Finset.le_sup hc) C' hC'
  refine ⟨C'', k'', hC'', hk'', fun R _ A => ?_⟩
  -- the class of the image of `C` is that of the image of the lift
  have h1 : curveClass o R A (f '' C) =
      curveClass o R A (f '' (Subtype.val '' C₁ c : Set S)) := by
    have hiso' : SmoothIsotopic C (Subtype.val '' C₁ c : Set S) :=
      (SmoothMulticurveClass.smoothIsotopic_of_mem hC (hC₀ c)).trans (hiso c)
    obtain ⟨n, cc, hcc, hd, rfl⟩ := SmoothMulticurveClass.isSmoothMulticurve_of_mem hC
    obtain ⟨n', γ, hγ, hγC, -⟩ := hC₁ c
    have hS : IsCurveSystem fun i t => (γ i t : S) := hγ.toIsCurveSystem.coe_opens
    obtain ⟨e, he⟩ := SkeinAlgebra.exists_algEquiv_curveClass_image (R := R) (A := A) hf
    have e1 := he n cc (fun i => (hcc i).1) hd
    have e2 := he n' (fun i => range fun t => (γ i t : S)) hS.isSmoothSimpleClosedCurve
      hS.pairwise_disjoint_range
    have e3 := curveClass_eq_of_smoothIsotopic o R A (fun i => (hcc i).1) hd hiso'
    rw [hγC, image_val_iUnion_range] at e3 ⊢
    rw [← e1, ← e2, e3]
  exact h1.trans ((hcl R A).trans (hcl' R A))

/-- **The automorphisms which carry finitely many classes into the cone.**  Let `T` be a
triangulation of the oriented surface `S` without boundary by a pants pattern `Q` and `lam` its
restriction to the complement `U` of the vertices, a smooth ideal triangulation.  Every finite
set of isotopy classes of smooth multicurves of `S` is carried to classes of subsets in normal
position with edge numbers in the cone by an automorphism of the skein algebra of `S` which
sends the class of every smooth multicurve to the class of a smooth multicurve: the
automorphism induced by the diffeomorphism of `Skein.exists_diffeo_forall_mem_coneVectors`. -/
theorem SkeinAlgebra.exists_algEquiv_forall_mem_coneVectors (R : Type w) [CommRing R] (A : Rˣ)
    (hST : IsSmoothClosedTriangulation o T lam) (hQ : T.side = Q.side)
    (s : Finset (SmoothMulticurveClass S)) :
    ∃ e : SkeinAlgebra o R A ≃ₐ[R] SkeinAlgebra o R A,
      (∀ C, IsSmoothMulticurve C → ∃ C' : Set S, IsSmoothMulticurve C' ∧
        e (curveClass o R A C) = curveClass o R A C') ∧
      ∀ c ∈ s, ∀ C ∈ c, ∃ (C' : Set U) (k : Γ ⊕ P × Fin 3 × Bool → ℤ),
        lam.IsNormalCurve C' k ∧ k ∈ Q.coneVectors ∧
        e (curveClass o R A C) = curveClass o R A (Subtype.val '' C' : Set S) := by
  obtain ⟨f, hf, h⟩ := exists_diffeo_forall_mem_coneVectors hST hQ s
  obtain ⟨e, he⟩ := SkeinAlgebra.exists_algEquiv_curveClass_image (R := R) (A := A) hf
  refine ⟨e, fun C hC => ⟨f '' C, SkeinAlgebra.isSmoothMulticurve_image_of_mem_diffeoGroup hf hC,
    ?_⟩, fun c hc C hC => ?_⟩
  · obtain ⟨n, cc, hcc, hd, rfl⟩ := hC
    exact he n cc (fun i => (hcc i).1) hd
  · obtain ⟨C', k, hC', hk, hcl⟩ := h c hc C hC
    refine ⟨C', k, hC', hk, ?_⟩
    obtain ⟨n, cc, hcc, hd, rfl⟩ := SmoothMulticurveClass.isSmoothMulticurve_of_mem hC
    rw [he n cc (fun i => (hcc i).1) hd]
    exact hcl R A

end Pants

end Skein
