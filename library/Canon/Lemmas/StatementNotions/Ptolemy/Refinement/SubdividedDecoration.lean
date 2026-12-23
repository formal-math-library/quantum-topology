/-
Decorations on a subdivided gluing.
-/
import Canon.Lemmas.StatementNotions.Ptolemy.Refinement.FlagCosets
import Canon.Lemmas.StatementNotions.Ptolemy.SmallLoops

/-!
# Decorations on a subdivided gluing

A flag lift is a homeomorphism of the space of the barycentric subdivision onto that of an
ordered gluing which is given on each flag tetrahedron by a map into its tetrahedron with the
same supports. Along it every decoration of the gluing with coordinates in the variety gives a
decoration of the subdivision with the pulled back representation and the same signed element.

## Main definitions

* `TetrahedralGluing.FlagLift`: flag lifts.

## Main results

* `Ptolemy.exists_subdividedDecoration`: the decoration.
-/

noncomputable section

open Set Topology Matrix Equiv
open scoped unitInterval

universe v

namespace TetrahedralGluing

variable {τ : Type v} (g : TetrahedralGluing τ)

/-- A homeomorphism from the space of the subdivision with a map on each flag tetrahedron that
gives it and keeps the supports. -/
structure FlagLift where
  /-- The homeomorphism. -/
  homeo : g.subdivision.space ≃ₜ g.space
  /-- The map of a flag tetrahedron into its tetrahedron. -/
  lift : τ × Perm (Fin 4) → C(stdSimplex ℝ (Fin 4), stdSimplex ℝ (Fin 4))
  homeo_mk : ∀ x y, homeo (Quot.mk _ ⟨x, y⟩) = Quot.mk _ ⟨x.1, lift x y⟩
  lift_eq_zero : ∀ x y i,
    (lift x y).1 (x.2 i) = 0 ↔ ∀ k, i ≤ k → y.1 k = 0

variable {g} (Φ : g.FlagLift)

namespace FlagLift

/-- Only vertices go to vertices of their tetrahedra. -/
theorem lift_ne_one {x : τ × Perm (Fin 4)} {y : stdSimplex ℝ (Fin 4)}
    (hy : ∀ i, y.1 i ≠ 1) (i : Fin 4) : (Φ.lift x y).1 i ≠ 1 := by
  intro h
  obtain ⟨i, rfl⟩ := x.2.surjective i
  have hzero : ∀ j, j ≠ i → (Φ.lift x y).1 (x.2 j) = 0 := fun j hj => by
    have h2 := (Φ.lift x y).2.2
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (x.2 i)), h] at h2
    exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ => (Φ.lift x y).2.1 k).1 (by linarith) _
      (Finset.mem_erase.2 ⟨x.2.injective.ne hj, Finset.mem_univ _⟩)
  have hi : i = 0 := by
    by_contra hi
    have hall := (Φ.lift_eq_zero x y 0).1 (hzero 0 (Ne.symm hi))
    have := y.2.2
    simp [hall] at this
  subst hi
  have hall := (Φ.lift_eq_zero x y 1).1 (hzero 1 (by decide))
  have := y.2.2
  rw [Fin.sum_univ_four, hall 1 le_rfl, hall 2 (by decide), hall 3 (by decide)] at this
  exact hy 0 (by linarith)

/-- The map on points that are no vertices. -/
def idealLift : C(IdealPoint (τ × Perm (Fin 4)), IdealPoint τ) :=
  ⟨fun z => ⟨⟨z.1.1.1, Φ.lift z.1.1 z.1.2⟩, Φ.lift_ne_one z.2⟩, by
    have h : Continuous fun p : Σ _ : τ × Perm (Fin 4), ↥(stdSimplex ℝ (Fin 4)) =>
        (⟨p.1.1, Φ.lift p.1 p.2⟩ : Σ _ : τ, ↥(stdSimplex ℝ (Fin 4))) :=
      continuous_sigma fun x =>
        (@continuous_sigmaMk τ (fun _ => ↥(stdSimplex ℝ (Fin 4))) _ x.1).comp (Φ.lift x).continuous
    exact (h.comp continuous_subtype_val).subtype_mk _⟩

/-- Only vertices go to vertices. -/
theorem homeo_notMem_idealVertices {p : g.subdivision.space}
    (hp : p ∉ g.subdivision.idealVertices) : Φ.homeo p ∉ g.idealVertices := by
  obtain ⟨w, hw⟩ := g.subdivision.idealMk_surjective ⟨p, hp⟩
  rw [show p = Quot.mk _ ⟨w.1.1, w.1.2⟩ from (congrArg Subtype.val hw).symm, Φ.homeo_mk]
  exact not_mem_idealVertices g (Φ.lift_ne_one w.2)

/-- The map of the complements of the vertices. -/
def complMap : C(↥(g.subdivision.idealVerticesᶜ), ↥(g.idealVerticesᶜ)) :=
  ⟨fun z => ⟨Φ.homeo z.1, Φ.homeo_notMem_idealVertices z.2⟩,
    (Φ.homeo.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem complMap_idealMk (z : IdealPoint (τ × Perm (Fin 4))) :
    Φ.complMap (g.subdivision.idealMk z) = g.idealMk (Φ.idealLift z) :=
  Subtype.ext (Φ.homeo_mk z.1.1 z.1.2)

variable {G Q : Type*} [Group G] [MulAction G Q]

/-- The holonomy along the image of a segment. -/
theorem hol_map_segmentPath (F : g.FrameSystem G Q) (x y : IdealPoint (τ × Perm (Fin 4)))
    (h : x.1.1 = y.1.1) :
    F.primitives.hol ((g.subdivision.segmentPath x y h).map Φ.complMap.continuous) =
      F.change (Φ.idealLift x) * (F.change (Φ.idealLift y))⁻¹ := by
  rw [F.hol_eq_of_lift _ (Φ.idealLift.continuous.comp (segment x y h).continuous)
    fun s => (Φ.complMap_idealMk _).symm]
  simp

/-- The holonomy along an image does not see casts of the path. -/
theorem hol_map_cast (F : g.FrameSystem G Q) {p q p' q' : ↥(g.subdivision.idealVerticesᶜ)}
    (γ : Path p q) (e : p' = p) (e' : q' = q) :
    F.primitives.hol ((γ.cast e e').map Φ.complMap.continuous) =
      F.primitives.hol (γ.map Φ.complMap.continuous) := by
  subst e e'
  rfl

/-- The two lifts of the centre of a face of the subdivision that is not on a face of the gluing
are equal. -/
theorem idealLift_facePoint_of_ne (f : (τ × Perm (Fin 4)) × Fin 4) (hf : f.2 ≠ 3) :
    Φ.idealLift (facePoint (g.subdivision.partner f)) = Φ.idealLift (facePoint f) := by
  have e : Φ.complMap (g.subdivision.idealMk (facePoint f)) =
      Φ.complMap (g.subdivision.idealMk (facePoint (g.subdivision.partner f))) :=
    congrArg Φ.complMap (g.subdivision.faceCentre_eq f)
  rw [complMap_idealMk, complMap_idealMk] at e
  refine Subtype.ext (g.eq_of_mk_eq_of_interior (fun c hc => ?_) (congrArg Subtype.val e)).symm
  obtain ⟨i, rfl⟩ := f.1.2.surjective c
  have h3 := (Φ.lift_eq_zero f.1 (towardsFace f.2 1) i).1 hc 3 (Fin.le_last i)
  revert h3
  simp [towardsFace, Ne.symm hf]

/-- The lifts of the centre of a face of the subdivision on a face of the gluing. -/
theorem coord_idealLift_facePoint (x : τ × Perm (Fin 4)) (c : Fin 4) :
    (Φ.idealLift (facePoint (x, 3))).coord c = 0 ↔ c = x.2 3 := by
  obtain ⟨i, rfl⟩ := x.2.surjective c
  refine (Φ.lift_eq_zero x (towardsFace 3 1) i).trans ⟨fun h => ?_, fun h k hk => ?_⟩
  · by_contra hi
    have := h i le_rfl
    have hi3 : i ≠ 3 := fun e => hi (congrArg x.2 e)
    revert this
    simp [towardsFace, hi3]
  · obtain rfl := x.2.injective h
    obtain rfl : k = 3 := le_antisymm (Fin.le_last k) hk
    simp [towardsFace]

end FlagLift

end TetrahedralGluing

namespace Ptolemy

open TetrahedralGluing

variable {τ : Type v} {g : TetrahedralGluing τ} {n : ℕ}

/-- Exchanging two neighbours in an order keeps the cosets at the other barycentres. -/
theorem flagCoset_mul_swap (Z : Fin 3 → Coset n) (q : Fin 4 → Coset n) (π : Perm (Fin 4))
    {k i : Fin 4} (hk : k ≠ 3) (hi : i ≠ k) :
    flagCoset Z q (π * swap k (k + 1)) i = flagCoset Z q π i := by
  fin_cases k <;> fin_cases i <;>
    first
    | exact absurd rfl hk
    | exact absurd rfl hi
    | simp [flagCoset, Equiv.swap_apply_of_ne_of_ne, min_comm, max_comm]

variable (Φ : g.FlagLift)

/-- The transport along the images of paths. -/
def pulledTransport (F : g.FrameSystem (SpecialLinearGroup (Fin n) ℂ) (Coset n)) :
    PathTransport ↥(g.subdivision.idealVerticesᶜ) (SpecialLinearGroup (Fin n) ℂ) where
  toFun γ := F.primitives.hol (γ.map Φ.complMap.continuous)
  map_trans γ γ' := by rw [Path.map_trans, F.primitives.hol_trans]
  map_homotopic hγ := F.primitives.hol_eq_of_homotopic (hγ.map Φ.complMap)

variable (F : g.FrameSystem (SpecialLinearGroup (Fin n) ℂ) (Coset n)) (Z : Fin 3 → Coset n)
  (hQ : ∀ t, IsGeneralPosition (F.frame t))

/-- The decoration of the subdivision by the cosets on the flags. -/
def subdividedDecoration {y₀ : ↥(g.subdivision.idealVerticesᶜ)} :
    DecoratedRepresentation g.subdivision (ContinuousMap.id _) y₀ n where
  rep := decorationRep (pulledTransport Φ F)
  coset x ξ i := (transport (pulledTransport Φ F) ξ * F.change (Φ.idealLift (centrePoint x))) •
    flagCoset Z (F.frame x.1) x.2 i
  coset_equivariant p x ξ i := by
    rw [← mul_smul, ← mul_assoc, transport_trans]
    rfl
  coset_crossing f ξ i hi := by
    obtain ⟨⟨t, π⟩, k⟩ := f
    set A := Φ.idealLift (facePoint ((t, π), k))
    set B := Φ.idealLift (facePoint (g.subdivision.partner ((t, π), k)))
    have hAB : g.idealMk A = g.idealMk B :=
      (Φ.complMap_idealMk (facePoint ((t, π), k))).symm.trans
        ((congrArg Φ.complMap (g.subdivision.faceCentre_eq ((t, π), k))).trans
          (Φ.complMap_idealMk (facePoint (g.subdivision.partner ((t, π), k)))))
    obtain ⟨m, hm, hfl⟩ : ∃ m, F.change B = F.change A * m ∧
        m • flagCoset Z (F.frame (g.subdivision.partner ((t, π), k)).1.1)
            (g.subdivision.partner ((t, π), k)).1.2 i =
          flagCoset Z (F.frame t) π i := by
      by_cases hk : k = 3
      · subst hk
        obtain ⟨m, hm⟩ := F.exists_match (t, π 3)
        have hpt : (g.subdivision.partner ((t, π), 3)).1 =
            ((g.partner (t, π 3)).1, g.vertexMap (t, π 3) * π) := by
          simp [subdivision, flagStep]
        have hA0 : ∀ c, A.coord c = 0 ↔ c = π 3 := Φ.coord_idealLift_facePoint (t, π)
        let w : IdealPoint τ := ⟨⟨(g.partner (t, π 3)).1,
          relabelPoint (g.vertexMap (t, π 3))⁻¹ A.1.2⟩, fun c => A.2 _⟩
        have hc : ∀ c, w.coord (g.vertexMap (t, π 3) c) = A.coord c := fun c =>
          congrArg A.coord ((g.vertexMap (t, π 3)).symm_apply_apply c)
        have hAw : g.idealMk A = g.idealMk w :=
          Subtype.ext (Quot.sound ⟨π 3, (hA0 _).2 rfl, rfl, hc⟩)
        have hw0 : ∀ c, w.coord c = 0 ↔ c = g.vertexMap (t, π 3) (π 3) := fun c => by
          obtain ⟨c, rfl⟩ := (g.vertexMap (t, π 3)).surjective c
          rw [hc, hA0, EmbeddingLike.apply_eq_iff_eq]
        have hB0 : B.coord (g.vertexMap (t, π 3) (π 3)) = 0 := by
          have h2 := (Φ.coord_idealLift_facePoint (g.subdivision.partner ((t, π), 3)).1
            ((g.subdivision.partner ((t, π), 3)).1.2 3)).2 rfl
          rw [show g.vertexMap (t, π 3) (π 3) = (g.subdivision.partner ((t, π), 3)).1.2 3 by
            rw [hpt]; rfl]
          exact h2
        have hBt : B.1.1 = w.1.1 := congrArg Prod.fst hpt
        have hwB : w = B := by
          refine IdealPoint.ext hBt.symm ?_
          have e : Quot.mk g.Glued ⟨w.1.1, w.1.2⟩ = Quot.mk g.Glued ⟨w.1.1, B.1.2⟩ :=
            (congrArg Subtype.val (hAw.symm.trans hAB)).trans (congrArg (Quot.mk g.Glued)
              (Sigma.ext hBt (heq_of_eq rfl)))
          exact congrArg Subtype.val (g.eq_of_mk_eq_of_face hw0 hB0 e)
        refine ⟨m, hwB ▸ F.change_eq hAw ⟨g.vertexMap (t, π 3),
          g.carries_of_glued F.isOrdered ((hA0 _).2 rfl) hc,
          fun c hc' => hm c fun e => hc' ((hA0 c).2 e)⟩, ?_⟩
        rw [hpt]
        exact flagCoset_vertexMap Z F.isOrdered F.frame hQ (t, π 3) hm rfl hi
      · have hpt : (g.subdivision.partner ((t, π), k)).1 = (t, π * swap k (k + 1)) := by
          simp [subdivision, flagStep, hk]
        refine ⟨1, ?_, ?_⟩
        · rw [mul_one]
          exact congrArg F.change (Φ.idealLift_facePoint_of_ne ((t, π), k) hk)
        · rw [one_smul, hpt]
          exact flagCoset_mul_swap Z _ π hk hi
    have hcr : F.primitives.hol ((g.subdivision.crossing ((t, π), k)).map Φ.complMap.continuous) =
        F.change (Φ.idealLift (centrePoint (t, π))) * (F.change A)⁻¹ *
          (F.change B *
            (F.change (Φ.idealLift (centrePoint (g.subdivision.partner ((t, π), k)).1)))⁻¹) := by
      refine (congrArg F.primitives.hol ((congrArg (fun γ : Path _ _ => γ.map _)
        (g.subdivision.crossing_eq ((t, π), k))).trans (Path.map_trans _ _ _))).trans ?_
      refine (F.primitives.hol_trans _ _).trans ?_
      refine congrArg₂ (· * ·) (Φ.hol_map_segmentPath F _ _ _) ?_
      refine Eq.trans ?_ (Φ.hol_map_segmentPath F (facePoint (g.subdivision.partner ((t, π), k)))
        (centrePoint (g.subdivision.partner ((t, π), k)).1) rfl)
      exact Φ.hol_map_cast F _ _ _
    show (transport (pulledTransport Φ F) (ξ.trans (Path.Homotopic.Quotient.mk
        ((g.subdivision.crossing ((t, π), k)).map (ContinuousMap.id _).continuous))) *
      F.change (Φ.idealLift (centrePoint (g.subdivision.partner ((t, π), k)).1))) •
        flagCoset Z (F.frame (g.subdivision.partner ((t, π), k)).1.1)
          (g.subdivision.partner ((t, π), k)).1.2 i = _
    rw [transport_trans, show transport (pulledTransport Φ F) (Path.Homotopic.Quotient.mk
        ((g.subdivision.crossing ((t, π), k)).map (ContinuousMap.id _).continuous)) =
        F.primitives.hol ((g.subdivision.crossing ((t, π), k)).map Φ.complMap.continuous) from
          congrArg F.primitives.hol (Path.ext rfl), hcr, hm]
    have : ∀ T c₀ a c₁ : SpecialLinearGroup (Fin n) ℂ,
        T * (c₀ * a⁻¹ * (a * m * c₁⁻¹)) * c₁ = T * c₀ * m := fun T c₀ a c₁ => by group
    rw [this, mul_smul, hfl]

/-- The signs of the flags are opposite across the faces of the subdivision. -/
theorem subdivision_partner_eq_neg (hord : g.IsOrdered) (ε : τ → ℤ)
    (hsign : ∀ f : τ × Fin 4, ε (g.partner f).1 * (-1) ^ ((g.partner f).2 : ℕ) =
      -(ε f.1 * (-1) ^ (f.2 : ℕ))) (f : (τ × Perm (Fin 4)) × Fin 4) :
    ε (g.subdivision.partner f).1.1 * Perm.sign (g.subdivision.partner f).1.2 *
        (-1) ^ ((g.subdivision.partner f).2 : ℕ) =
      -(ε f.1.1 * Perm.sign f.1.2 * (-1) ^ (f.2 : ℕ)) := by
  obtain ⟨⟨t, π⟩, k⟩ := f
  show ε (g.flagStep k (t, π)).1 * Perm.sign (g.flagStep k (t, π)).2 * (-1) ^ (k : ℕ) = _
  by_cases hk : k = 3
  · subst hk
    have key : ∀ (ν : Perm (Fin 4)) (a b : Fin 4), ν a = b →
        (∀ i j : Fin 3, i < j → ν (a.succAbove i) < ν (a.succAbove j)) →
          (Perm.sign ν : ℤ) = (-1) ^ (a : ℕ) * (-1) ^ (b : ℕ) := by decide
    have hν := key (g.vertexMap (t, π 3)) (π 3) _ (g.vertexMap_self (t, π 3)) fun i j hij =>
      hord (t, π 3) _ _ (Fin.succAbove_ne _ _) (Fin.succAbove_ne _ _)
        (Fin.strictMono_succAbove _ hij)
    have h := hsign (t, π 3)
    simp only [flagStep, if_true, map_mul, Units.val_mul, hν]
    simp only at h
    have h1 : ((-1 : ℤ) ^ ((π 3 : Fin 4) : ℕ)) * (-1) ^ ((π 3 : Fin 4) : ℕ) = 1 := by
      rw [← mul_pow]; simp
    linear_combination ((-1 : ℤ) ^ ((π 3 : Fin 4) : ℕ) * Perm.sign π *
      (-1) ^ ((3 : Fin 4) : ℕ)) * h - (ε t * Perm.sign π * (-1) ^ ((3 : Fin 4) : ℕ)) * h1
  · have hne : k ≠ k + 1 := (by decide : ∀ k : Fin 4, k ≠ k + 1) k
    simp [flagStep, hk, Perm.sign_swap hne]

/-- **The subdivided decoration.** A decoration with coordinates in the variety gives one of the
subdivision along a flag lift, with the pulled back representation, coordinates in the variety of
the subdivision and the same signed element. -/
theorem exists_subdividedDecoration [Fintype τ] (hn : 2 ≤ n) (hord : g.IsOrdered)
    [PathConnectedSpace ↥(g.idealVerticesᶜ)]
    [PathConnectedSpace ↥(g.subdivision.idealVerticesᶜ)] (ε : τ → ℤ)
    (hsign : ∀ f : τ × Fin 4, ε (g.partner f).1 * (-1) ^ ((g.partner f).2 : ℕ) =
      -(ε f.1 * (-1) ^ (f.2 : ℕ))) (ε' : τ × Perm (Fin 4) → ℤ)
    (hε' : ∀ x, ε' x = ε x.1 * Perm.sign x.2)
    {y₀ : ↥(g.subdivision.idealVerticesᶜ)}
    (d : DecoratedRepresentation g (ContinuousMap.id _) (Φ.complMap y₀) n)
    {c ℓ : τ → Index n → ℂ} (hc : c ∈ variety g n) (hco : d.HasCoordinates c)
    (hℓ : IsLogarithm g c ℓ) :
    ∃ (d' : DecoratedRepresentation g.subdivision (ContinuousMap.id _) y₀ n)
      (c' ℓ' : τ × Perm (Fin 4) → Index n → ℂ) (hc' : c' ∈ variety g.subdivision n)
      (hℓ' : IsLogarithm g.subdivision c' ℓ'),
      d'.IsGeneric ∧ d'.HasCoordinates c' ∧
      (∀ p, d'.rep p = d.rep (FundamentalGroup.map Φ.complMap y₀ p)) ∧
      ∑ x, ε' x • simplexElement g.subdivision hc' hℓ' x = ∑ t, ε t • simplexElement g hc hℓ t := by
  have hord' : g.subdivision.IsOrdered := fun f b b' _ _ h => h
  obtain ⟨F, hF⟩ := exists_frameSystem hord hc
  let T : PathTransport ↥(g.idealVerticesᶜ) (SpecialLinearGroup (Fin n) ℂ) :=
    ⟨F.primitives.hol, F.primitives.hol_trans, F.primitives.hol_eq_of_homotopic⟩
  let d₁ := decoration (ι := ContinuousMap.id ↥(g.idealVerticesᶜ)) (y₀ := Φ.complMap y₀) T F
    fun γ => congrArg F.primitives.hol (Path.ext rfl)
  have hco₁ : d₁.HasCoordinates c := DecoratedRepresentation.hasCoordinates_iff.2 fun t ξ p => by
    show c t p = cosetDet (fun i => (transport T ξ * _) • F.frame t i) p.1
    rw [cosetDet_smul _ p.2.1, hF t p.1 p.2.1, extendCoord_index]
  obtain ⟨⟨t₀, -⟩, -⟩ := Quot.exists_rep (Φ.complMap y₀).1
  have : Nonempty τ := ⟨t₀⟩
  obtain ⟨a, ha, -⟩ := DecoratedRepresentation.equivalent_of_hasCoordinates hord
    (g.exists_nhds_loop_null_compl_idealVertices hord)
    (fun p q η => (Quotient.exists_rep η).imp fun b hb =>
      (congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)).trans hb) hc hco₁ hco
  have hQ : ∀ t, IsGeneralPosition (F.frame t) := fun t =>
    quadGeneric_iff.1 fun p hp => (hF t p hp).trans_ne (extendCoord_ne_zero hc t p)
  obtain ⟨Z, hZ⟩ := exists_flagCoset_translates F.frame hQ
  let d₂ := (subdividedDecoration Φ F Z hQ (y₀ := y₀)).translate a
  have hgen₂ : d₂.IsGeneric := DecoratedRepresentation.isGeneric_iff.2 fun x ξ p hp => by
    show cosetDet (fun i => a • ((_ : SpecialLinearGroup (Fin n) ℂ) • flagCoset Z _ _ i)) p ≠ 0
    rw [cosetDet_smul a hp, cosetDet_smul _ hp]
    exact quadGeneric_iff.2 ((hZ x.1).isGeneralPosition x.2) p hp
  obtain ⟨c', hc', hco₂⟩ := DecoratedRepresentation.exists_mem_variety hord' hgen₂
  obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ', IsLogarithm g.subdivision c' ℓ' :=
    ⟨fun x p => Complex.log (c' x p), fun x p => Complex.exp_log (hc'.2.1 x p),
      fun f p q hp hq => congrArg Complex.log (hc'.2.2.1 f p q hp hq)⟩
  have hsign' : ∀ f, ε' (g.subdivision.partner f).1 * (-1) ^ ((g.subdivision.partner f).2 : ℕ) =
      -(ε' f.1 * (-1) ^ (f.2 : ℕ)) := fun f => by
    simpa [hε'] using subdivision_partner_eq_neg hord ε hsign f
  refine ⟨d₂, c', ℓ', hc', hℓ', hgen₂, hco₂, fun p => ?_, ?_⟩
  · rw [ha]
    refine congrArg (fun u => a * u * a⁻¹) ?_
    show decorationRep (pulledTransport Φ F) p = decorationRep T _
    obtain ⟨q, rfl⟩ : ∃ q, q⁻¹ = p := ⟨p⁻¹, inv_inv p⟩
    show transport _ (FundamentalGroup.toPath q⁻¹⁻¹) = transport _ (FundamentalGroup.toPath (_)⁻¹)
    rw [map_inv, inv_inv, inv_inv]
    induction q using Path.Homotopic.Quotient.ind with | mk γ => ?_
    rfl
  · let ξ : ∀ x, Path.Homotopic.Quotient y₀ (g.subdivision.centre x) := fun x =>
      Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)
    let ξ₁ : ∀ t, Path.Homotopic.Quotient (Φ.complMap y₀) (g.centre t) := fun t =>
      Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath _ _)
    rw [d₂.sum_zsmul_simplexElement hn hord' ε' hsign' hc' hco₂ hℓ' ξ,
      d₁.sum_zsmul_simplexElement hn hord ε hsign hc hco₁ hℓ ξ₁]
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_)
      ((sum_cosetClass_flagCoset Z hn hord ε hsign F.frame hQ hZ F.exists_match).trans
        (Finset.sum_congr rfl fun t _ => congrArg _ (cosetClass_smul hn _ _).symm))
    rw [hε']
    exact congrArg _ ((cosetClass_smul hn a _).trans (cosetClass_smul hn _ _))

end Ptolemy

end
