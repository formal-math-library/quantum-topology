/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.Diagram
import Canon.Lemmas.QuantumTrace.Unique.ArcParam
import Canon.Lemmas.QuantumTrace.Unique.CollarJunction
import Canon.Lemmas.QuantumTrace.CornerArcClass
import Canon.Lemmas.QuantumTrace.TriangleCurve
import Canon.Lemmas.Skein.PlaneChartBand
import Canon.Lemmas.Skein.Wall.Ends
import Canon.Lemmas.Manifold.CurveCrossings

/-!
# Reading a diagram from the shadows of the cores

Let a smooth surface with one triangular face have global plane coordinates, and let the
rectangles of a parametrisation of a tangle of the surface be collared.  If the shadows of the
cores, read in the plane coordinates, are immersed curves which cross transversally and pass
at most twice through a point, then the cores lie over a diagram of the face
(`Skein.IsTangleDiagram`, `Skein.IsCoreDiagram`): the curves of the diagram are the shadows in
barycentric coordinates.

## Main statements

* `Manifold.finite_crossings_pair_of_deriv`: two curves of a normed space which cross
  transversally at the parameters of a square meet at finitely many pairs of parameters of the
  square.
* `Surface.hasDerivAt_planeToTriangle`, `Surface.linearIndependent_planeToTriangle`: velocities
  of plane curves in barycentric coordinates.
* `Skein.isTangleDiagram_of_plane`: regular shadows of the cores of a parametrisation which run
  along collar lines near the ends are the curves of a diagram, and the cores lie over them.
* `Skein.exists_isCoreDiagram_of_plane`: the cores of a collared parametrisation with regular
  shadows lie over a diagram.
-/

open scoped Manifold ContDiff Topology
open Set

universe u v t

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Finitely many crossings in a square.**  Two `C¹` curves `γ`, `δ` of a normed space meet at
finitely many pairs of parameters of the square `[a, b]²`, the pairs of a relation `same` not
being counted, provided that at every pair of the square at which they meet either `same` holds
at all nearby pairs at which they meet, or the two velocities are linearly independent. -/
theorem finite_crossings_pair_of_deriv {γ δ : ℝ → E} (hγ : ContDiff ℝ 1 γ)
    (hδ : ContDiff ℝ 1 δ) (same : ℝ → ℝ → Prop) {a b : ℝ}
    (hsame : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, γ s = δ t → same s t →
      ∃ U ∈ 𝓝 s, ∃ V ∈ 𝓝 t, ∀ s' ∈ U, ∀ t' ∈ V, γ s' = δ t' → same s' t')
    (htrans : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, γ s = δ t → ¬ same s t →
      LinearIndependent ℝ ![deriv γ s, deriv δ t]) :
    {q : ℝ × ℝ | q.1 ∈ Icc a b ∧ q.2 ∈ Icc a b ∧ γ q.1 = δ q.2 ∧ ¬ same q.1 q.2}.Finite := by
  set D : Set (ℝ × ℝ) := {q | γ q.1 = δ q.2 ∧ ¬ same q.1 q.2} with hD
  have hd : ∀ (ζ : ℝ → E) (r : ℝ),
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ζ r (1 : ℝ) : E) = deriv ζ r := by
    intro ζ r
    rw [mfderiv_eq_fderiv]
    rfl
  have hloc : ∀ q ∈ (Icc a b ×ˢ Icc a b : Set (ℝ × ℝ)), ∃ W ∈ 𝓝 q, (W ∩ D).Finite := by
    rintro ⟨s₀, t₀⟩ ⟨hs₀, ht₀⟩
    by_cases heq : γ s₀ = δ t₀
    · by_cases hs : same s₀ t₀
      · obtain ⟨U, hU, V, hV, hUV⟩ := hsame s₀ hs₀ t₀ ht₀ heq hs
        refine ⟨U ×ˢ V, prod_mem_nhds hU hV, ?_⟩
        convert Set.finite_empty
        rw [Set.eq_empty_iff_forall_notMem]
        rintro ⟨s, t⟩ ⟨⟨hsU, htV⟩, hst, hns⟩
        exact hns (hUV s hsU t htV hst)
      · obtain ⟨U, hU, V, hV, hUV⟩ := exists_nhds_eq_of_transversal (I := 𝓘(ℝ, E))
          (contMDiff_iff_contDiff.mpr hγ s₀) (contMDiff_iff_contDiff.mpr hδ t₀) heq
          (by rw [hd, hd]; exact htrans s₀ hs₀ t₀ ht₀ heq hs)
        refine ⟨U ×ˢ V, prod_mem_nhds hU hV, (Set.finite_singleton (s₀, t₀)).subset ?_⟩
        rintro ⟨s, t⟩ ⟨⟨hsU, htV⟩, hst, -⟩
        obtain ⟨rfl, rfl⟩ := hUV s hsU t htV hst
        rfl
    · have hopen : IsOpen {q : ℝ × ℝ | γ q.1 ≠ δ q.2} :=
        isOpen_ne_fun (hγ.continuous.comp continuous_fst) (hδ.continuous.comp continuous_snd)
      refine ⟨_, hopen.mem_nhds heq, ?_⟩
      convert Set.finite_empty
      rw [Set.eq_empty_iff_forall_notMem]
      rintro ⟨s, t⟩ ⟨hne, hst, -⟩
      exact hne hst
  choose! W hW hfin using hloc
  have hK : IsCompact (Icc a b ×ˢ Icc a b : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨T, hTK, hT⟩ := hK.elim_nhds_subcover W hW
  refine (Set.Finite.biUnion T.finite_toSet fun q hq => hfin q (hTK q hq)).subset ?_
  rintro ⟨s, t⟩ ⟨hs, ht, hst, hns⟩
  obtain ⟨q, hq, hqW⟩ := mem_iUnion₂.mp (hT (mk_mem_prod hs ht))
  exact mem_iUnion₂.mpr ⟨q, hq, hqW, hst, hns⟩

end Manifold

namespace Surface

/-- The velocity of a plane curve read in barycentric coordinates. -/
theorem hasDerivAt_planeToTriangle {P : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {τ : ℝ} (h : HasDerivAt P v τ) :
    HasDerivAt (fun s => planeToTriangle (P s)) ![-v 0 - v 1, v 0, v 1] τ := by
  have hc : ∀ i : Fin 2, HasDerivAt (fun s => P s i) (v i) τ := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt τ h
  have h0 := hc 0
  have h1 := hc 1
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · have h2 := ((hasDerivAt_const τ (1 : ℝ)).sub h0).sub h1
    rw [zero_sub] at h2
    exact h2
  · exact h0
  · exact h1

/-- Independent velocities of plane curves stay independent in barycentric coordinates. -/
theorem linearIndependent_planeToTriangle {v w : EuclideanSpace ℝ (Fin 2)}
    (h : LinearIndependent ℝ ![v, w]) :
    LinearIndependent ℝ ![(![-v 0 - v 1, v 0, v 1] : Fin 3 → ℝ), ![-w 0 - w 1, w 0, w 1]] := by
  rw [LinearIndependent.pair_iff] at h ⊢
  intro s t hst
  refine h s t ?_
  have e1 := congrFun hst 1
  have e2 := congrFun hst 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, Matrix.cons_val_two] at e1 e2
  ext i
  fin_cases i
  · simpa using e1
  · simpa using e2

end Surface

namespace Skein

open KRel Surface

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {F : Type v} {E : Type t} {lam : Surface.IdealTriangulation S F E} {n m : ℕ}

/-- **Reading a diagram from the shadows.**  Let the surface have one face, with global plane
coordinates `pl`.  If the shadows of the cores of a parametrisation of a tangle, read in the
plane coordinates by smooth curves `P k`, are immersed, cross transversally, have no triple
points, and run along collar lines of the triangle near the ends of the arcs, then the shadows,
in barycentric coordinates, are the curves of a diagram, and the cores lie over them. -/
theorem isTangleDiagram_of_plane [Subsingleton F]
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {f : Fin m → F}
    (hca : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a)
    {par : EuclideanSpace ℝ (Fin 2) → S} {pl : S → EuclideanSpace ℝ (Fin 2)}
    (hpc : IsPlaneCoordinates Surface.openPlaneTriangle
      (Surface.planeToTriangle ⁻¹' Surface.idealTriangle) par pl)
    (hpl : ∀ (f : F) (x : Surface.idealTriangle),
      pl (lam.faceMap f x) = Surface.triangleToPlane x)
    {P : Fin n ⊕ Fin m → ℝ → EuclideanSpace ℝ (Fin 2)} (hP : ∀ k, ContDiff ℝ ∞ (P k))
    (hcore : ∀ k, ∀ τ ∈ coreDom (n := n) (m := m) k, P k τ = pl (core c a k τ).1)
    (himm : ∀ k, ∀ τ ∈ coreDom (n := n) (m := m) k, deriv (P k) τ ≠ 0)
    (htrans : ∀ k k' τ τ', τ ∈ coreDom (n := n) (m := m) k →
      τ' ∈ coreDom (n := n) (m := m) k' → ¬ SameParam k k' τ τ' → P k τ = P k' τ' →
      LinearIndependent ℝ ![deriv (P k) τ, deriv (P k') τ'])
    (htriple : ∀ k k' k'' τ τ' τ'', τ ∈ coreDom (n := n) (m := m) k →
      τ' ∈ coreDom (n := n) (m := m) k' → τ'' ∈ coreDom (n := n) (m := m) k'' →
      P k τ = P k' τ' → P k' τ' = P k'' τ'' →
      SameParam k k' τ τ' ∨ SameParam k' k'' τ' τ'' ∨ SameParam k k'' τ τ'')
    (hcollar : ∀ (j : Fin m) (b : Bool), ∃ (k : Fin 3) (t v δ : ℝ), 0 < v ∧ 0 < δ ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam b| ≤ δ →
        planeToTriangle (P (Sum.inr j) τ) = collarPoint k t (v * |τ - endParam b|)) :
    ∃ g : Fin n → F,
      IsTangleDiagram lam g (fun i τ => planeToTriangle (P (Sum.inl i) τ)) f
        (fun j τ => planeToTriangle (P (Sum.inr j) τ)) ∧
      (∀ i τ, (c i (τ, 0)).1 =
        lam.arcCurve (g i) (fun τ => planeToTriangle (P (Sum.inl i) τ)) τ) ∧
      ∀ j, ∀ τ ∈ Icc (0 : ℝ) 1, (a j (τ, 0)).1 =
        lam.arcCurve (f j) (fun τ => planeToTriangle (P (Sum.inr j) τ)) τ := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- a face for the closed curves
  obtain ⟨g⟩ : Nonempty (Fin n → F) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨Fin.elim0⟩
    · obtain ⟨f₀, -, -⟩ := lam.exists_faceMap_eq (c ⟨0, hn⟩ (0, 0)).1
      exact ⟨fun _ => f₀⟩
  have hf₀ : ∀ f₀ : F, Function.Injective (lam.side f₀) := fun f₀ k k' hkk' =>
    (Prod.ext_iff.1 (hside (a₁ := (f₀, k)) (a₂ := (f₀, k')) hkk')).2
  -- the characteristic map of the face inverts the plane coordinates
  have hface : ∀ (f₀ : F) (s : S),
      lam.faceMap f₀ ⟨planeToTriangle (pl s), hpc.pl_mem s⟩ = s := by
    intro f₀ s
    obtain ⟨x₀, rfl⟩ := (lam.isHomeomorph_faceMap_of_injective f₀ (hf₀ f₀)).surjective s
    congr 1
    apply Subtype.ext
    change planeToTriangle (pl (lam.faceMap f₀ x₀)) = x₀
    rw [hpl, planeToTriangle_triangleToPlane x₀.2]
  have harc : ∀ (f₀ : F) (z : ℝ → Fin 3 → ℝ) (τ : ℝ) (s : S), z τ = planeToTriangle (pl s) →
      lam.arcCurve f₀ z τ = s := by
    intro f₀ z τ s hz
    have hmem : z τ ∈ idealTriangle := by
      rw [hz]
      exact hpc.pl_mem s
    rw [lam.arcCurve_of_mem f₀ hmem]
    have hsub : (⟨z τ, hmem⟩ : idealTriangle) = ⟨planeToTriangle (pl s), hpc.pl_mem s⟩ :=
      Subtype.ext hz
    rw [hsub, hface]
  -- interior points and boundary points in barycentric coordinates
  have hint : ∀ s : S, s ∉ (𝓡∂ 2).boundary S → ∀ i, 0 < planeToTriangle (pl s) i := by
    intro s hs
    by_contra hcon
    exact hs ((hpc.mem_boundary_iff s).2 hcon)
  have hbd : ∀ s : S, s ∈ (𝓡∂ 2).boundary S ↔ ∃ i, planeToTriangle (pl s) i = 0 := by
    intro s
    rw [hpc.mem_boundary_iff]
    constructor
    · intro hnot
      by_contra hcon
      exact hnot fun i => lt_of_le_of_ne (idealTriangle_nonneg (hpc.pl_mem s) i)
        fun hi => hcon ⟨i, hi.symm⟩
    · rintro ⟨i, hi⟩ hmem
      exact (hmem i).ne' hi
  -- the shadows of the cores
  have hcl : ∀ (i : Fin n) (τ : ℝ), P (Sum.inl i) τ = pl (c i (τ, 0)).1 := fun i τ =>
    hcore (Sum.inl i) τ (mem_univ τ)
  have har : ∀ (j : Fin m), ∀ τ ∈ Icc (0 : ℝ) 1, P (Sum.inr j) τ = pl (a j (τ, 0)).1 :=
    fun j τ hτ => hcore (Sum.inr j) τ hτ
  have hclint : ∀ (i : Fin n) (τ : ℝ), (c i (τ, 0)).1 ∉ (𝓡∂ 2).boundary S := by
    intro i τ hmem
    have h1 : ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).IsInteriorPoint (c i (τ, 0)) :=
      hca.1.1.2.2.2.2 i τ 0 (by simp)
    exact (((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1 h1
      ((mem_boundary_prod_iff _).2 hmem)
  have harbd : ∀ (j : Fin m), ∀ τ ∈ Icc (0 : ℝ) 1,
      ((a j (τ, 0)).1 ∈ (𝓡∂ 2).boundary S ↔ τ = 0 ∨ τ = 1) := by
    intro j τ hτ
    rw [← mem_boundary_prod_iff]
    exact hca.1.2.2.2.2.1 j (τ, 0) ⟨hτ, h0⟩
  have hper : ∀ (i : Fin n) (z : ℤ) (τ : ℝ), P (Sum.inl i) (τ + z) = P (Sum.inl i) τ := by
    intro i z τ
    rw [hcl, hcl, apply_add_int_of_periodic (hca.1.1.2.1 i) z τ 0]
  -- the barycentric coordinates of the shadows
  have hcoord : ∀ k (i : Fin 3), ContDiff ℝ ∞ fun τ => planeToTriangle (P k τ) i := by
    intro k i
    have hc : ∀ l : Fin 2, ContDiff ℝ ∞ fun τ => P k τ l := fun l =>
      (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp (hP k)
    fin_cases i
    · exact (contDiff_const.sub (hc 0)).sub (hc 1)
    · exact hc 0
    · exact hc 1
  have hder : ∀ k τ, HasDerivAt (fun s => planeToTriangle (P k s))
      ![-(deriv (P k) τ) 0 - (deriv (P k) τ) 1, (deriv (P k) τ) 0, (deriv (P k) τ) 1] τ :=
    fun k τ => hasDerivAt_planeToTriangle
      ((hP k).differentiable (by simp)).differentiableAt.hasDerivAt
  have hdne : ∀ k τ, deriv (P k) τ ≠ 0 →
      ∃ i, deriv (fun s => planeToTriangle (P k s) i) τ ≠ 0 := by
    intro k τ hne
    have hd := hasDerivAt_pi.1 (hder k τ)
    by_contra hcon
    apply hne
    ext l
    fin_cases l
    · have h1 := (hd 1).deriv
      by_contra h2
      exact hcon ⟨1, by rw [h1]; exact h2⟩
    · have h1 := (hd 2).deriv
      by_contra h2
      exact hcon ⟨2, by rw [h1]; exact h2⟩
  -- the curves of the diagram
  set y : Fin n → ℝ → Fin 3 → ℝ := fun i τ => planeToTriangle (P (Sum.inl i) τ) with hy
  set x : Fin m → ℝ → Fin 3 → ℝ := fun j τ => planeToTriangle (P (Sum.inr j) τ) with hx
  have hcurve : ∀ k, diagramCurve y x k = fun τ => planeToTriangle (P k τ) := by
    rintro (i | j) <;> rfl
  have hdom : ∀ k τ, τ ∈ diagramDom n m k → τ ∈ Icc (0 : ℝ) 1 := by
    rintro (i | j) τ hτ
    · exact Ico_subset_Icc_self hτ
    · exact hτ
  have hcd : ∀ k τ, τ ∈ Icc (0 : ℝ) 1 → τ ∈ coreDom (n := n) (m := m) k := by
    rintro (i | j) τ hτ
    · exact mem_univ τ
    · exact hτ
  have hnot : ∀ k k' τ τ', τ ∈ diagramDom n m k → τ' ∈ diagramDom n m k' →
      (k, τ) ≠ (k', τ') → ¬ SameParam k k' τ τ' := by
    rintro k k' τ τ' hτ hτ' hne ⟨rfl, h | ⟨hk, z, hz⟩⟩
    · exact hne (by rw [h])
    · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hk
      have hτ1 : τ ∈ Ico (0 : ℝ) 1 := hτ
      have hτ2 : τ' ∈ Ico (0 : ℝ) 1 := hτ'
      have hz0 : z = 0 := by
        have h1 : (z : ℝ) < 1 := by linarith [hτ1.1, hτ2.2]
        have h2 : (-1 : ℝ) < z := by linarith [hτ1.2, hτ2.1]
        have h1' : z < 1 := by exact_mod_cast h1
        have h2' : -1 < z := by exact_mod_cast h2
        omega
      subst hz0
      exact hne (by rw [hz]; simp)
  have heqP : ∀ k k' τ τ', diagramCurve y x k τ = diagramCurve y x k' τ' → P k τ = P k' τ' := by
    intro k k' τ τ' h
    rw [hcurve, hcurve] at h
    have := congrArg triangleToPlane h
    rwa [triangleToPlane_planeToTriangle, triangleToPlane_planeToTriangle] at this
  -- parameters which are the same point of the tangle, near one another
  have hsameloc : ∀ k k' τ τ', τ ∈ coreDom (n := n) (m := m) k → SameParam k k' τ τ' →
      ∃ U ∈ 𝓝 τ, ∃ V ∈ 𝓝 τ', ∀ s ∈ U, ∀ t ∈ V, P k s = P k' t → SameParam k k' s t := by
    rintro k k' τ τ' hτ ⟨rfl, hsame⟩
    obtain ⟨z, hz, hzper, hzsame⟩ : ∃ z : ℤ, τ' = τ + z ∧ (∀ s, P k (s + z) = P k s) ∧
        ∀ s, SameParam k k s (s + z) := by
      rcases hsame with rfl | ⟨hk, z, hz⟩
      · exact ⟨0, by simp, fun s => by simp, fun s => by simpa using SameParam.rfl⟩
      · obtain ⟨i, rfl⟩ := Sum.isLeft_iff.1 hk
        exact ⟨z, hz, fun s => hper i z s, fun s => ⟨rfl, Or.inr ⟨hk, z, rfl⟩⟩⟩
    have hmf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (P k) τ ≠ 0 := by
      intro h0
      apply himm k τ hτ
      have h1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (P k) τ (1 : ℝ) :
          EuclideanSpace ℝ (Fin 2)) = deriv (P k) τ := by
        rw [mfderiv_eq_fderiv]
        rfl
      rw [← h1, h0]
      rfl
    obtain ⟨U, hU, hinj⟩ := Manifold.exists_nhds_injOn_of_mfderiv_ne_zero
      (contMDiff_iff_contDiff.mpr ((hP k).of_le (by simp)) τ) hmf
    refine ⟨U, hU, (fun t => t - (z : ℝ)) ⁻¹' U, ?_, fun s hs t ht hst => ?_⟩
    · refine (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds ?_
      rw [hz]
      simpa using hU
    · have h1 : P k (t - z) = P k t := by
        have := hzper (t - z)
        rw [sub_add_cancel] at this
        exact this.symm
      have h2 : s = t - z := hinj hs ht (by rw [h1]; exact hst)
      have h3 := hzsame s
      have h4 : s + z = t := by rw [h2]; ring
      rwa [h4] at h3
  have hfinpair : ∀ k k', {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ q.2 ∈ Icc (0 : ℝ) 1 ∧
      P k q.1 = P k' q.2 ∧ ¬ SameParam k k' q.1 q.2}.Finite := by
    intro k k'
    refine Manifold.finite_crossings_pair_of_deriv ((hP k).of_le (by simp))
      ((hP k').of_le (by simp)) (SameParam k k') ?_ ?_
    · intro s hs t ht _ hsame
      exact hsameloc k k' s t (hcd k s hs) hsame
    · intro s hs t ht hst hns
      exact htrans k k' s t (hcd k s hs) (hcd k' t ht) hns hst
  -- the cores lie over the curves
  have hloopcore : ∀ i τ, (c i (τ, 0)).1 = lam.arcCurve (g i) (y i) τ := fun i τ =>
    (harc (g i) (y i) τ _ (by rw [← hcl])).symm
  have harccore : ∀ j, ∀ τ ∈ Icc (0 : ℝ) 1, (a j (τ, 0)).1 = lam.arcCurve (f j) (x j) τ :=
    fun j τ hτ => (harc (f j) (x j) τ _ (by rw [← har j τ hτ])).symm
  refine ⟨g, ⟨fun i => ⟨hcoord (Sum.inl i), fun τ => planeToTriangle_sum _, ?_, ?_, ?_⟩,
    fun j => ⟨hcoord (Sum.inr j), fun τ => planeToTriangle_sum _, ?_, ?_, ?_, ?_, ?_⟩, hcollar,
    ?_, ?_, ?_⟩, hloopcore, harccore⟩
  · -- the closed curves stay in the open triangle
    intro τ i'
    have h1 := hint _ (hclint i τ) i'
    rwa [← hcl] at h1
  · intro τ
    have h1 := hper i 1 τ
    rw [Int.cast_one] at h1
    show planeToTriangle (P (Sum.inl i) (τ + 1)) = planeToTriangle (P (Sum.inl i) τ)
    rw [h1]
  · exact fun τ => hdne (Sum.inl i) τ (himm (Sum.inl i) τ (mem_univ τ))
  · intro τ hτ
    show planeToTriangle (P (Sum.inr j) τ) ∈ idealTriangle
    rw [har j τ hτ]
    exact hpc.pl_mem _
  · exact fun τ hτ => hdne (Sum.inr j) τ (himm (Sum.inr j) τ hτ)
  · intro τ hτ
    show (∃ i, planeToTriangle (P (Sum.inr j) τ) i = 0) ↔ τ = 0 ∨ τ = 1
    rw [har j τ hτ, ← hbd, harbd j τ hτ]
  · exact fun i _ => isBoundarySide_of_injective hf₀ (f j) i
  · exact fun i _ => isBoundarySide_of_injective hf₀ (f j) i
  · -- the crossings are the images of finitely many pairs of parameters
    refine (Set.finite_iUnion fun p : (Fin n ⊕ Fin m) × (Fin n ⊕ Fin m) =>
      (hfinpair p.1 p.2).image fun q : ℝ × ℝ =>
        (diagramFace g f p.1, diagramCurve y x p.1 q.1)).subset ?_
    rintro Q ⟨k, k', τ, τ', hτ, hτ', hne, hQ, hQ'⟩
    exact mem_iUnion.2 ⟨(k, k'), (τ, τ'), ⟨hdom k τ hτ, hdom k' τ' hτ',
      heqP k k' τ τ' (Prod.ext_iff.1 (hQ.trans hQ'.symm)).2, hnot k k' τ τ' hτ hτ' hne⟩, hQ⟩
  · intro k k' τ τ' hτ hτ' hne _ heq
    have h1 := htrans k k' τ τ' (hcd k τ (hdom k τ hτ)) (hcd k' τ' (hdom k' τ' hτ'))
      (hnot k k' τ τ' hτ hτ' hne) (heqP k k' τ τ' heq)
    rw [hcurve, hcurve, (hder k τ).deriv, (hder k' τ').deriv]
    exact linearIndependent_planeToTriangle h1
  · intro k k' k'' τ τ' τ'' hτ hτ' hτ'' _ _ heq heq'
    by_contra hcon
    have h1 : (k, τ) ≠ (k', τ') := fun h => hcon (Or.inl h)
    have h2 : (k', τ') ≠ (k'', τ'') := fun h => hcon (Or.inr (Or.inl h))
    have h3 : (k, τ) ≠ (k'', τ'') := fun h => hcon (Or.inr (Or.inr h))
    rcases htriple k k' k'' τ τ' τ'' (hcd k τ (hdom k τ hτ)) (hcd k' τ' (hdom k' τ' hτ'))
      (hcd k'' τ'' (hdom k'' τ'' hτ'')) (heqP k k' τ τ' heq) (heqP k' k'' τ' τ'' heq')
      with h | h | h
    · exact hnot k k' τ τ' hτ hτ' h1 h
    · exact hnot k' k'' τ' τ'' hτ' hτ'' h2 h
    · exact hnot k k'' τ τ'' hτ hτ'' h3 h

/-- **Reading a diagram.**  Let the surface have one face, with global plane coordinates `pl`,
and let the rectangles of a parametrisation of a tangle be collared.  If the shadows of the cores,
read in the plane coordinates by smooth curves `P k`, are immersed, cross transversally and have
no triple points, then the cores lie over a diagram. -/
theorem exists_isCoreDiagram_of_plane [Subsingleton F]
    (hside : Function.Injective fun p : F × Fin 3 => lam.side p.1 p.2)
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} {f : Fin m → F}
    (hca : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) (hcol : IsCollared lam f a)
    {par : EuclideanSpace ℝ (Fin 2) → S} {pl : S → EuclideanSpace ℝ (Fin 2)}
    (hpc : IsPlaneCoordinates Surface.openPlaneTriangle
      (Surface.planeToTriangle ⁻¹' Surface.idealTriangle) par pl)
    (hpl : ∀ (f : F) (x : Surface.idealTriangle),
      pl (lam.faceMap f x) = Surface.triangleToPlane x)
    {P : Fin n ⊕ Fin m → ℝ → EuclideanSpace ℝ (Fin 2)} (hP : ∀ k, ContDiff ℝ ∞ (P k))
    (hcore : ∀ k, ∀ τ ∈ coreDom (n := n) (m := m) k, P k τ = pl (core c a k τ).1)
    (himm : ∀ k, ∀ τ ∈ coreDom (n := n) (m := m) k, deriv (P k) τ ≠ 0)
    (htrans : ∀ k k' τ τ', τ ∈ coreDom (n := n) (m := m) k →
      τ' ∈ coreDom (n := n) (m := m) k' → ¬ SameParam k k' τ τ' → P k τ = P k' τ' →
      LinearIndependent ℝ ![deriv (P k) τ, deriv (P k') τ'])
    (htriple : ∀ k k' k'' τ τ' τ'', τ ∈ coreDom (n := n) (m := m) k →
      τ' ∈ coreDom (n := n) (m := m) k' → τ'' ∈ coreDom (n := n) (m := m) k'' →
      P k τ = P k' τ' → P k' τ' = P k'' τ'' →
      SameParam k k' τ τ' ∨ SameParam k' k'' τ' τ'' ∨ SameParam k k'' τ τ'') :
    ∃ (g : Fin n → F) (y : Fin n → ℝ → Fin 3 → ℝ) (x : Fin m → ℝ → Fin 3 → ℝ),
      IsTangleDiagram lam g y f x ∧ IsCoreDiagram lam g y f x c a := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨kk, tt, cc, hh, δ, ρ, hδ, hρ, hcc, hdiff, hform⟩ := hcol
  have hZmem : ∀ j b, ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam b| ≤ δ →
      collarPoint (kk j b) (tt j b) (cc j b * |τ - endParam b|) ∈ idealTriangle := by
    intro j b τ hτ hle
    obtain ⟨hc0, hct, ht1⟩ := hcc j b
    have h1 : cc j b * |τ - endParam b| ≤ cc j b * δ := mul_le_mul_of_nonneg_left hle hc0.le
    exact collarPoint_mem_idealTriangle (kk j b)
      (lt_of_le_of_lt (mul_nonneg hc0.le hδ.le) hct) ht1
      (mul_nonneg hc0.le (abs_nonneg _)) (h1.trans hct.le)
  have hafst : ∀ j b τ (hτ : τ ∈ Icc (0 : ℝ) 1) (hle : |τ - endParam b| ≤ δ),
      (a j (τ, 0)).1 = lam.faceMap (f j)
        ⟨collarPoint (kk j b) (tt j b) (cc j b * |τ - endParam b|), hZmem j b τ hτ hle⟩ := by
    intro j b τ hτ hle
    have h1 := congrArg Prod.fst (hform j b τ hτ hle 0 h0)
    rw [h1]
    exact lam.arcCurve_of_mem (f j)
      (x := fun τ' => collarPoint (kk j b) (tt j b) (cc j b * |τ' - endParam b|))
      (hZmem j b τ hτ hle)
  have hZ : ∀ j b, ∀ τ ∈ Icc (0 : ℝ) 1, |τ - endParam b| ≤ δ →
      planeToTriangle (P (Sum.inr j) τ) =
        collarPoint (kk j b) (tt j b) (cc j b * |τ - endParam b|) := by
    intro j b τ hτ hle
    have har : P (Sum.inr j) τ = pl (a j (τ, 0)).1 := hcore (Sum.inr j) τ hτ
    rw [har, hafst j b τ hτ hle, hpl, planeToTriangle_triangleToPlane (hZmem j b τ hτ hle)]
  obtain ⟨g, hdiag, hloop, harc⟩ := isTangleDiagram_of_plane hside hca hpc hpl hP hcore himm
    htrans htriple fun j b => ⟨kk j b, tt j b, cc j b, δ, (hcc j b).1, hδ, hZ j b⟩
  refine ⟨g, _, _, hdiag, hloop, harc, fun j b => ?_⟩
  refine ⟨δ, hh j b, ρ, hδ, hρ, fun τ hτ hle s hs => ?_⟩
  rw [hform j b τ hτ hle s hs, ← harc j τ hτ]
  have h1 := congrArg Prod.fst (hform j b τ hτ hle 0 h0)
  rw [h1]

end Skein
