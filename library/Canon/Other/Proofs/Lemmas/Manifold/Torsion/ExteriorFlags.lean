import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExteriorMonomial
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ChainSimplices
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RetractFaces
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.BarycentricCells
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.FullSubcomplexRetraction

/-!
# The monomial of the torsion off a full subcomplex of a triangulation

Let the complement of a subcomplex of a smooth triangulation be that of a link in the sphere. In
a subdivision along flags the flags that start off the subcomplex span a full subcomplex, onto
which that complement retracts. So the faces off the subcomplex, twisted by linking values of the
segments between their points, have with one sign the monomial of the two sums of segments times
the Alexander–Conway function as torsion.

## Main results

* `Canon.EndingFlag.exists_univ_image_seq_eq`, `Canon.EndingFlag.eq_of_univ_image_seq_eq`
* `Canon.SmoothTriangulation.IsFlagSubdivision.exists_sign_torsion_off_eq_exp_mul`
* `Canon.SmoothTriangulation.IsFlagSubdivision.exists_sign_torsion_off_eq_monomial`
-/

noncomputable section

open Set Topology Complex
open scoped Manifold
open Canon.BasedChainComplex (IsSquareZero twist ofFaces)

namespace Canon

namespace EndingFlag

variable {V ι : Type*} [DecidableEq ι] {face : ι → Finset V} {dim : ι → ℕ} {q : ι → Prop} {m : ℕ}

/-- A chain of faces in `q` is the set of the faces of a flag. -/
theorem exists_univ_image_seq_eq (hinj : Function.Injective face)
    (hcard : ∀ s, (face s).card = dim s + 1) (hm : ∀ s, dim s ≤ m) {t : Finset ι}
    (hne : t.Nonempty) (hchain : ∀ r ∈ t, ∀ s ∈ t, face r ⊆ face s ∨ face s ⊆ face r)
    (hq : ∀ s ∈ t, q s) :
    ∃ r : EndingFlag (fun r s => face r ⊂ face s) q m,
      Finset.univ.image (r.seq rfl) = t := by
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  have hdim : Set.InjOn dim t := fun r hr s hs e => hinj <|
    (hchain r hr s hs).elim (fun h => Finset.eq_of_subset_of_card_le h (by rw [hcard, hcard, e]))
      fun h => (Finset.eq_of_subset_of_card_le h (by rw [hcard, hcard, e])).symm
  have hc : (t.image dim).card = t.card := Finset.card_image_of_injOn hdim
  obtain ⟨k, hk⟩ : ∃ k, t.card = k + 1 :=
    ⟨t.card - 1, by have := Finset.card_pos.2 hne; omega⟩
  have hkm : k < m + 1 := by
    have := Finset.card_le_card (show t.image dim ⊆ Finset.range (m + 1) from
      Finset.image_subset_iff.2 fun s _ => Finset.mem_range.2 (Nat.lt_succ_of_le (hm s)))
    rw [hc, hk, Finset.card_range] at this
    omega
  let e := (t.image dim).orderEmbOfFin (hc.trans hk)
  choose f hft hfe using fun i =>
    Finset.mem_image.1 ((t.image dim).orderEmbOfFin_mem (hc.trans hk) i)
  have hflag : IsFlagFor (fun r s => face r ⊂ face s) f := isFlagFor_iff_liftFun.2 fun i j hij => by
    have hlt : dim (f i) < dim (f j) := by rw [hfe, hfe]; exact e.strictMono hij
    refine ((hchain _ (hft i) _ (hft j)).resolve_right fun h => ?_).ssubset_of_ne fun h => ?_
    · have := Finset.card_le_card h
      rw [hcard, hcard] at this
      omega
    · exact hlt.ne (congrArg dim (hinj h))
  refine ⟨⟨⟨k, hkm⟩, f, hflag, hq _ (hft _)⟩, Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.2 fun i _ => hft i) ?_⟩
  rw [Finset.card_image_of_injective]
  · exact hk.le.trans_eq (Fintype.card_fin _).symm
  · exact fun i j h => e.injective
      (((hfe i).symm.trans (congrArg dim (show f i = f j from h))).trans (hfe j))

/-- A flag is determined by the set of its faces. -/
theorem eq_of_univ_image_seq_eq (hcard : ∀ s, (face s).card = dim s + 1)
    {r s : EndingFlag (fun r s => face r ⊂ face s) q m}
    (h : Finset.univ.image (r.seq rfl) = Finset.univ.image (s.seq rfl)) : r = s := by
  have : IsTrans ι fun r s => face r ⊂ face s := ⟨fun _ _ _ h h' => h.trans h'⟩
  obtain ⟨k, f, hf⟩ := r
  obtain ⟨l, f', hf'⟩ := s
  change Finset.univ.image f = Finset.univ.image f' at h
  have hmono : ∀ {k} {f : Fin (k + 1) → ι}, IsFlagFor (fun r s => face r ⊂ face s) f →
      StrictMono (dim ∘ f) := fun hf i j hij => by
    have := Finset.card_lt_card (isFlagFor_iff_liftFun.1 hf i j hij)
    rw [hcard, hcard] at this
    simpa using this
  have hinjf := (hmono hf.1).injective.of_comp
  obtain rfl : k = l := Fin.ext (by
    have := congrArg Finset.card h
    rw [Finset.card_image_of_injective _ hinjf,
      Finset.card_image_of_injective _ (hmono hf'.1).injective.of_comp] at this
    simpa using this)
  obtain rfl : f = f' := funext fun i => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (h.le (Finset.mem_image_of_mem f (Finset.mem_univ i)))
    have hd : dim ∘ f = dim ∘ f' := ((hmono hf.1).range_inj (hmono hf'.1)).1 (by
      rw [range_comp, range_comp, ← Fintype.coe_image_univ, ← Fintype.coe_image_univ, h])
    rw [← hj, (hmono hf'.1).injective ((congrArg dim hj).trans (congrFun hd i))]
  rfl

end EndingFlag

namespace SmoothTriangulation.IsFlagSubdivision

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {T T' : SmoothTriangulation 3 M} {F : Fin T'.numVertices → Finset (Fin T.numVertices)}

omit [T2Space M] in
/-- The coordinates of a point in the triangulation from those in the subdivision. -/
theorem weights_eq (h : T.IsFlagSubdivision T' F) (p : M) :
    T.weights p = ∑ v, T'.weights p v • simplexBarycentre (F v) := by
  obtain ⟨y, hy, hyp⟩ := h.exists_linear (T'.homeo.symm p)
  rw [T'.homeo.apply_symm_apply] at hyp
  have e : T.weights p = (y : Fin T.numVertices → ℝ) := by
    rw [Triangulation.weights, hyp, T.homeo.symm_apply_apply]
  exact e.trans hy

omit [T2Space M] in
/-- The coordinates in the triangulation vanish off `C` exactly when those in the subdivision
vanish off the faces in `C`. -/
theorem simplex_eq (h : T.IsFlagSubdivision T' F) (C : Finset (Fin T.numVertices)) :
    T.simplex C = T'.simplex (Finset.univ.filter fun v => F v ⊆ C) := by
  ext p
  obtain ⟨r, -, hr⟩ := mem_iUnion₂.1 (T.weights_mem p)
  obtain ⟨r', -, hr'⟩ := mem_iUnion₂.1 (T'.weights_mem p)
  rw [Triangulation.mem_simplex_iff_weights, Triangulation.mem_simplex_iff_weights]
  refine ⟨fun hp => ⟨hr'.1, fun v hv => ?_⟩, fun hp => ⟨hr.1, fun i hi => ?_⟩⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    obtain ⟨i, hiv, hiC⟩ := Finset.not_subset.1 hv
    have h0 := hp.2 i hiC
    rw [h.weights_eq, Finset.sum_apply] at h0
    have := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => mul_nonneg (hr'.1.1 w)
      (by simp only [simplexBarycentre]; split_ifs <;> positivity)).1 h0 v (Finset.mem_univ v)
    simpa [simplexBarycentre, hiv, Finset.card_eq_zero, (h.nonempty v).ne_empty] using this
  · rw [h.weights_eq, Finset.sum_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : F v ⊆ C
    · simp [simplexBarycentre, show i ∉ F v from fun hiv => hi (hv hiv)]
    · simp [hp.2 v (by simpa using hv)]

omit [T2Space M] in
/-- Two points of a simplex off a subcomplex are joined in the simplex off it. -/
theorem exists_path_off {C s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces)
    {x y : ↥(T.simplex C)ᶜ} (hx : (x : M) ∈ T.simplex s) (hy : (y : M) ∈ T.simplex s) :
    ∃ γ : Path x y, ∀ t, (γ t : M) ∈ T.simplex s := by
  have hxs := Triangulation.mem_simplex_iff_weights _ |>.1 hx
  have hys := Triangulation.mem_simplex_iff_weights _ |>.1 hy
  let a : unitInterval → Fin T.numVertices → ℝ := fun t =>
    (1 - (t : ℝ)) • T.weights x + (t : ℝ) • T.weights y
  have has : ∀ t, a t ∈ closedSimplex s := fun t =>
    ⟨convex_stdSimplex ℝ _ hxs.1 hys.1 (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _),
      fun v hv => by simp [a, hxs.2 v hv, hys.2 v hv]⟩
  let q : unitInterval → M := fun t => T.homeo ⟨a t, mem_iUnion₂.2 ⟨_, hs, has t⟩⟩
  have hw : ∀ t, T.weights (q t) = a t := fun t => by simp [q, Triangulation.weights]
  have hqC : ∀ t, q t ∉ T.simplex C := fun t hc => by
    rw [Triangulation.mem_simplex_iff_weights, hw] at hc
    have key : ∀ z : ↥(T.simplex C)ᶜ, (z : M) ∈ T.simplex s →
        ∃ i ∉ C, 0 < T.weights z i := fun z _ => by
      by_contra h0
      exact z.2 ((Triangulation.mem_simplex_iff_weights _).2 ⟨T.weights_mem_stdSimplex z,
        fun i hi => ((T.weights_mem_stdSimplex (z : M)).1 i).antisymm'
          (not_lt.1 fun hlt => h0 ⟨i, hi, hlt⟩)⟩)
    rcases t.2.1.eq_or_lt with ht | ht
    · obtain ⟨i, hi, hpos⟩ := key x hx
      have := hc.2 i hi
      simp [a, ← ht] at this
      linarith
    · obtain ⟨i, hi, hpos⟩ := key y hy
      have := hc.2 i hi
      simp only [a, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      have := mul_nonneg (sub_nonneg.2 t.2.2) ((T.weights_mem_stdSimplex (x : M)).1 i)
      nlinarith [mul_pos ht hpos]
  refine ⟨{ toFun := fun t => ⟨q t, hqC t⟩, source' := Subtype.ext ?_, target' := Subtype.ext ?_ },
    fun t => ⟨_, has t, rfl⟩⟩
  · exact T.homeo.symm.injective (Subtype.ext ((hw 0).trans (by simp [a, Triangulation.weights])))
  · exact T.homeo.symm.injective (Subtype.ext ((hw 1).trans (by simp [a, Triangulation.weights])))

omit [T2Space M] in
/-- Minus the linking values of paths in the simplices, changed by a coboundary, add on triangles
in a simplex. -/
theorem linkingValues_add {C : Finset (Fin T.numVertices)} {L : Link}
    {e : ↥(L.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ}
    {W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    {θ : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    (hW : ∀ s ∈ T.complex.faces, ∀ (x y : ↥(T.simplex C)ᶜ) (γ : Path x y),
      (∀ t, (γ t : M) ∈ T.simplex s) → ∀ i,
        W x y i = -L.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) +
          θ y i - θ x i)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces) {x y z : ↥(T.simplex C)ᶜ}
    (hx : (x : M) ∈ T.simplex s) (hy : (y : M) ∈ T.simplex s) (hz : (z : M) ∈ T.simplex s) :
    W x y + W y z = W x z := by
  obtain ⟨γ, hγ⟩ := exists_path_off hs hx hy
  obtain ⟨δ, hδ⟩ := exists_path_off hs hy hz
  funext i
  rw [Pi.add_apply, hW _ hs x y γ hγ, hW _ hs y z δ hδ, hW _ hs x z (γ.trans δ) (fun t => by
    rw [Path.trans_apply]; split_ifs <;> [exact hγ _; exact hδ _]) i, Path.map_trans,
    Link.linkingCocycle_trans]
  ring

open Classical in
/-- The flags that start off the subcomplex are the cells of a retract of its complement, with
exponents that differ by a coboundary from minus `W` between their first faces and with one sign
and one monomial as torsion. -/
theorem exists_firstFlags_cells (h : T.IsFlagSubdivision T' F)
    (C : Finset (Fin T.numVertices)) (hle : ∀ s ∈ T.complex.faces, s.card - 1 ≤ 3)
    {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hT : L.IsOpenTubeFamily τ) (e : ↥(L.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ)
    (W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ)
    (θ : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ)
    (hW : ∀ s ∈ T.complex.faces, ∀ (x y : ↥(T.simplex C)ᶜ) (γ : Path x y),
      (∀ t, (γ t : M) ∈ T.simplex s) →
      ∀ i, W x y i = -L.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) +
        θ y i - θ x i)
    (pt : {s // s ∈ T.complex.faces} → ↥(T.simplex C)ᶜ)
    (hpt : ∀ f : {s // s ∈ T.complex.faces}, ¬f.1 ⊆ C → (pt f : M) ∈ T.simplex f.1)
    {f : (Fin L.numComponents → ℂ) → ℂ} (hf : L.IsUnsignedAlexanderConwayFunction f) :
    ∃ (τ' : Type) (_ : Fintype τ') (deg' : τ' → ℕ) (simplex : τ' → Finset (Fin T'.numVertices))
      (v : {s // s ∈ T.complex.faces} → Fin T'.numVertices)
      (φ : {f : (EndingFlag (fun r s : {s // s ∈ (SmoothTriangulation.toTriangulation
          T).complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C) 3) //
        ¬f.first.1 ⊆ C} ≃ τ')
      (g : τ' → τ' → Fin L.numComponents → ℤ)
      (B : {f : (EndingFlag (fun r s : {s // s ∈ (SmoothTriangulation.toTriangulation
          T).complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C) 3) //
        ¬f.first.1 ⊆ C} → Fin L.numComponents → ℤ),
      Function.Injective v ∧ (∀ r, deg' (φ r) = r.1.deg) ∧
      (∀ r, simplex (φ r) = Finset.univ.image (v ∘ r.1.seq rfl)) ∧
      (∀ r s, EndingFlag.incidence r.1 s.1 ≠ 0 →
        g (φ r) (φ s) = -W (pt s.1.first) (pt r.1.first) + B r - B s) ∧
      IsSquareZero deg' (fun r s => simplexIncidence (simplex r) (simplex s)) ∧
      (∀ r t t' s, simplexIncidence (simplex r) (simplex t) ≠ 0 →
        simplexIncidence (simplex t) (simplex s) ≠ 0 →
        simplexIncidence (simplex r) (simplex t') ≠ 0 →
        simplexIncidence (simplex t') (simplex s) ≠ 0 → g r t + g t s = g r t' + g t' s) ∧
      ∃ (ε : ℤˣ) (v : Fin L.numComponents → ℤ), ∀ u : Fin L.numComponents → ℂ,
        (∀ i, exp (2 * u i) ≠ 1) → ∀ ha : IsSquareZero deg'
          (twist (fun r s => simplexIncidence (simplex r) (simplex s))
            fun r s => exponentChar u (g r s) : τ' → τ' → ℂ),
        ((ofFaces deg' _ ha).IsAcyclic ↔ f u ≠ 0) ∧
          ∀ h : (ofFaces deg' _ ha).IsAcyclic,
            h.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (v i : ℂ) * u i) * f u := by
  let P := ↥(T.simplex C)ᶜ
  let R : {s // s ∈ T.complex.faces} → Set P := fun s => {y | (y : M) ∈ T.simplex s.1}
  have hface : ∀ s : {s // s ∈ T.complex.faces}, s.1.card = s.1.card - 1 + 1 := fun s => by
    have := Finset.card_pos.2 (T.complex.isRelLowerSet_faces s.2).1
    omega
  have hle₀ : ∀ s : {s // s ∈ T.complex.faces}, s.1.card - 1 ≤ 3 := fun s => hle s.1 s.2
  have hadd : ∀ s, ∀ x ∈ R s, ∀ y ∈ R s, ∀ z ∈ R s, W x y + W y z = W x z :=
    fun s x hx y hy z hz => linkingValues_add hW s.2 hx hy hz
  -- the flags that start off the subcomplex as simplices of the subdivision
  set D := Finset.univ.filter fun v => ¬F v ⊆ C with hD
  obtain ⟨cwM, finM, ⟨cell, hcell⟩, -⟩ := T'.exists_isBarycentricCellStructure
  let := cwM
  have := finM
  obtain ⟨cwS, finS, face', hs, hsub⟩ :=
    (T'.isSimplicialCells cell hcell).exists_fullSubcomplex D (S := T'.simplex D)
      (Set.ext fun p => T'.mem_simplex_iff_weights)
  let := cwS
  have := finS
  have hfin : _root_.Finite (Σ n, Cell (T'.simplex D) n) :=
    RelCWComplex.finite_iff_finite_cells.mp finS
  let := Fintype.ofFinite (Σ n, Cell (T'.simplex D) n)
  have hmem : ∀ a : Σ n, Cell (T'.simplex D) n, face' a.1 a.2 ∈ T'.complex.faces := fun a => by
    obtain ⟨p, hp⟩ := RelCWComplex.openCell_nonempty (C := (univ : Set (T'.simplex D))) a.1 a.2
    have hp' := (hs.image_openCell a.1 a.2).le (mem_image_of_mem _ hp)
    obtain ⟨r, hr, hpr⟩ := mem_iUnion₂.1 (T'.weights_mem p.1)
    exact (T'.complex.isRelLowerSet_faces hr).2
      (fun v hv => by_contra fun hvr => (hp'.2 v hv).ne' (hpr.2 v hvr))
      (Finset.card_pos.1 (by rw [hs.card_face]; omega))
  have hcellOf : ∀ t ∈ T'.complex.faces, t ⊆ D →
      ∃ a : Σ n, Cell (T'.simplex D) n, face' a.1 a.2 = t := by
    intro t ht htD
    have hne := (T'.complex.isRelLowerSet_faces ht).1
    have hx := simplexBarycentre_mem_openSimplex hne
    let p : T'.simplex D := ⟨T'.homeo ⟨_, mem_iUnion₂.2 ⟨t, ht, hx.1⟩⟩,
      T'.mem_simplex_iff_weights.2 (by
        simpa [Triangulation.weights] using closedSimplex_mono htD hx.1)⟩
    obtain ⟨n, a, ha⟩ : ∃ (n : ℕ) (a : Cell (T'.simplex D) n),
        p ∈ RelCWComplex.openCell n a := by
      simpa using
        (CWComplex.iUnion_openCell_eq_complex (C := (univ : Set (T'.simplex D)))).ge (mem_univ p)
    refine ⟨⟨n, a⟩, eq_of_mem_openSimplex ((hs.image_openCell n a).le (mem_image_of_mem _ ha)) ?_⟩
    simpa [p, Triangulation.weights] using hx
  choose v hv using fun s : {s // s ∈ T.complex.faces} => h.exists_vertex s.2
  have hvinj : Function.Injective v := fun r s hrs => Subtype.ext (by rw [← hv r, hrs, hv s])
  have hle' : ∀ {x y : {s // s ∈ T.complex.faces}}, x = y ∨ x.1 ⊂ y.1 → x.1 ⊆ y.1 :=
    fun h => h.elim (fun e => e ▸ subset_rfl) fun h => h.subset
  have : IsTrans {s // s ∈ T.complex.faces} fun r s => r.1 ⊂ s.1 :=
    ⟨fun _ _ _ h h' => h.trans h'⟩
  let Fl := {f : (EndingFlag (fun r s : {s // s ∈ (SmoothTriangulation.toTriangulation
      T).complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C) 3) // ¬f.first.1 ⊆ C}
  have hflag : ∀ r : Fl, ∃ a : Σ n, Cell (T'.simplex D) n,
      face' a.1 a.2 = Finset.univ.image (v ∘ r.1.seq rfl) := fun r => by
    have hmono := isFlagFor_iff_liftFun.1 (r.1.isFlagFor_seq rfl)
    refine hcellOf _ (h.mem_faces_iff.2 ⟨Finset.univ_nonempty.image _, ?_⟩) ?_
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      rw [hv, hv]
      rcases lt_trichotomy i j with hij | rfl | hij
      exacts [.inl (hmono i j hij).subset, .inl subset_rfl, .inr (hmono j i hij).subset]
    · simp only [Finset.image_subset_iff, Finset.mem_univ, forall_const, hD, Finset.mem_filter,
        true_and, Function.comp_apply, hv]
      intro i hiC
      refine r.2 (fun x hx => hiC ?_)
      rw [← r.1.seq_zero rfl] at hx
      rcases eq_or_lt_of_le (Fin.zero_le i) with hi | hi
      exacts [hi ▸ hx, (hmono 0 i hi).subset hx]
  choose c hc using hflag
  have hcdeg : ∀ r, (c r).1 = r.1.deg := fun r => by
    have := hs.card_face (c r).1 (c r).2
    have hmono := isFlagFor_iff_liftFun.1 (r.1.isFlagFor_seq rfl)
    rw [hc, Finset.card_image_of_injective _ (hvinj.comp fun i j hij => by
      rcases lt_trichotomy i j with h' | h' | h'
      exacts [((hmono i j h').ne (congrArg Subtype.val hij)).elim, h',
        ((hmono j i h').ne (congrArg Subtype.val hij.symm)).elim]),
      Finset.card_univ, Fintype.card_fin] at this
    omega
  have hcbij : Function.Bijective c := by
    refine ⟨fun r s hrs => Subtype.ext (EndingFlag.eq_of_univ_image_seq_eq hface
      (Finset.image_injective hvinj ?_)), fun a => ?_⟩
    · rw [Finset.image_image, Finset.image_image, ← hc r, ← hc s, hrs]
    have ha := hmem a
    have hvF : ∀ x, v ⟨F x, h.face_mem x⟩ = x := fun x => h.injective (hv _)
    obtain ⟨r, hr⟩ := EndingFlag.exists_univ_image_seq_eq (face := fun s : {s // s ∈
        T.complex.faces} => s.1) (q := fun s => ¬s.1 ⊆ C) (m := 3) Subtype.val_injective hface hle₀
      (t := (face' a.1 a.2).image fun x => (⟨F x, h.face_mem x⟩ : {s // s ∈ T.complex.faces}))
      ((T'.complex.isRelLowerSet_faces ha).1.image _)
      (by
        simp only [Finset.mem_image]
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        exact h.chain _ ha x hx y hy)
      (by
        simp only [Finset.mem_image]
        rintro _ ⟨x, hx, rfl⟩
        exact (Finset.mem_filter.1 (hsub a.1 a.2 hx)).2)
    have hfirst : ¬r.first.1 ⊆ C := by
      obtain ⟨x, hx, hxr⟩ := Finset.mem_image.1
        (hr.le (Finset.mem_image_of_mem (r.seq rfl) (Finset.mem_univ 0)))
      rw [← r.seq_zero rfl, ← hxr]
      exact (Finset.mem_filter.1 (hsub a.1 a.2 hx)).2
    refine ⟨⟨r, hfirst⟩, hs.face_injective ?_⟩
    show face' (c ⟨r, hfirst⟩).1 (c ⟨r, hfirst⟩).2 = face' a.1 a.2
    rw [hc, ← Finset.image_image]
    simp only [hr, Finset.image_image, Function.comp_def, hvF, Finset.image_id']
  let φ : Fl ≃ Σ n, Cell (T'.simplex D) n := Equiv.ofBijective c hcbij
  -- the complement retracts onto them
  obtain ⟨hsubY, r₀, hr₀, hom₀⟩ :=
    T'.exists_retraction_compl_simplex (Finset.univ.filter fun v => F v ⊆ C)
  have hDC : T'.simplex (Finset.univ.filter fun v => F v ⊆ C)ᶜ = T'.simplex D := by
    rw [Finset.compl_filter]
  let e₁ : ↥(L.sphereImage)ᶜ ≃ₜ ↥(T'.simplex (Finset.univ.filter fun v => F v ⊆ C))ᶜ :=
    e.trans (Homeomorph.setCongr (by rw [h.simplex_eq]))
  let e₂ := Homeomorph.setCongr hDC
  let incl : C(T'.simplex D, P) :=
    ((Homeomorph.setCongr (by rw [h.simplex_eq]) :
      ↥(T'.simplex (Finset.univ.filter fun v => F v ⊆ C))ᶜ ≃ₜ P) : C(_, P)).comp
        ((⟨inclusion hsubY, continuous_inclusion hsubY⟩ : C(_, _)).comp (e₂.symm : C(_, _)))
  let j : C(T'.simplex D, ↥(L.sphereImage)ᶜ) := (e.symm : C(P, _)).comp incl
  let rr : C(↥(L.sphereImage)ᶜ, T'.simplex D) :=
    (e₂ : C(_, _)).comp (r₀.comp (e₁ : C(_, _)))
  have hincl₀ : ∀ p, e₁ (e.symm (incl p)) = inclusion hsubY (e₂.symm p) := fun p => by
    have := congrArg Subtype.val (e.apply_symm_apply (incl p))
    exact Subtype.ext this
  have hrr : ∀ p, rr (j p) = p := fun p => by
    show e₂ (r₀ (e₁ (e.symm (incl p)))) = p
    rw [hincl₀, hr₀, e₂.apply_symm_apply]
  have hom : (j.comp rr).Homotopic (ContinuousMap.id _) := by
    have h1 := ((ContinuousMap.Homotopic.refl (e₁.symm : C(_, ↥(L.sphereImage)ᶜ))).comp hom₀).comp
      (ContinuousMap.Homotopic.refl (e₁ : C(↥(L.sphereImage)ᶜ, _)))
    have e0 : j.comp rr = ((e₁.symm : C(_, ↥(L.sphereImage)ᶜ)).comp
        ((⟨inclusion hsubY, continuous_inclusion hsubY⟩ : C(_, _)).comp r₀)).comp
          (e₁ : C(↥(L.sphereImage)ᶜ, _)) := by
      refine ContinuousMap.ext fun p => e₁.injective ?_
      show e₁ (e.symm (incl (e₂ (r₀ (e₁ p))))) = e₁ (e₁.symm (inclusion hsubY (r₀ (e₁ p))))
      rw [hincl₀, e₂.symm_apply_apply, e₁.apply_symm_apply]
    rw [e0]
    simpa using h1
  -- the exponents of the cells
  obtain ⟨g, hg, hgadd⟩ := L.exists_linkingExponents j hs
  have hincl : ∀ (a : Σ n, Cell (T'.simplex D) n) (r : Fl), c r = a →
      ∀ p ∈ RelCWComplex.closedCell (C := (univ : Set (T'.simplex D))) a.1 a.2,
        (incl p : M) ∈ T.simplex r.1.last.1 := by
    rintro a r rfl p hp
    have hp' : T'.weights p.1 ∈ closedSimplex (face' (c r).1 (c r).2) :=
      (hs.image_closedCell _).le (mem_image_of_mem _ hp)
    show (p : M) ∈ T.simplex r.1.last.1
    rw [Triangulation.mem_simplex_iff_weights]
    refine ⟨T.weights_mem_stdSimplex _, fun i hi => ?_⟩
    rw [h.weights_eq, Finset.sum_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x ∈ face' (c r).1 (c r).2
    · rw [hc] at hx
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hx
      have hsub' : (r.1.seq rfl l).1 ⊆ r.1.last.1 := by
        rw [← r.1.seq_last rfl]
        rcases eq_or_lt_of_le (Fin.le_last l) with hl | hl
        exacts [hl ▸ subset_rfl,
          (isFlagFor_iff_liftFun.1 (r.1.isFlagFor_seq rfl) l _ hl).subset]
      simp [simplexBarycentre, hv, show i ∉ (r.1.seq rfl l).1 from fun h' => hi (hsub' h')]
    · simp [hp'.2 x hx]
  let cc : (Σ n, Cell (T'.simplex D) n) → P := fun a => incl (cellCenter a.1 a.2)
  have hptR : ∀ r : Fl, pt r.1.first ∈ R r.1.last := fun r =>
    Triangulation.mem_simplex_iff_weights _ |>.2 (closedSimplex_mono
      (hle' r.1.first_eq_or_lt_last)
      (Triangulation.mem_simplex_iff_weights _ |>.1 (hpt _ r.2)))
  let B : Fl → Fin L.numComponents → ℤ := fun r =>
    W (cc (φ r)) (pt r.1.first) + θ (cc (φ r))
  have hgB : ∀ r s : Fl, EndingFlag.incidence r.1 s.1 ≠ 0 →
      g (φ r) (φ s) = -W (pt s.1.first) (pt r.1.first) + B r - B s := by
    intro r s hrs
    have hsubf : face' (φ r).1 (φ r).2 ⊆ face' (φ s).1 (φ s).2 := by
      show face' (c r).1 (c r).2 ⊆ face' (c s).1 (c s).2
      rw [hc, hc]
      obtain ⟨l, hl⟩ := EndingFlag.exists_of_incidence rfl (EndingFlag.deg_of_incidence hrs) hrs
      intro x hx
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
      refine Finset.mem_image.2 ⟨Fin.cast (by rw [EndingFlag.deg_of_incidence hrs]) (l.succAbove k),
        Finset.mem_univ _, ?_⟩
      simp only [Function.comp_apply, hl]
      rfl
    obtain ⟨γ, hγ⟩ := hs.exists_path_of_subset hsubf
    have hR : ∀ t, (incl (γ t) : M) ∈ T.simplex s.1.last.1 := fun t =>
      hincl _ s rfl _ (hγ ⟨t, rfl⟩)
    have hs0 : cc (φ s) ∈ R s.1.last := hR 0 |> fun h0 => by simpa [cc, R] using h0
    have hr0 : cc (φ r) ∈ R s.1.last := hR 1 |> fun h0 => by simpa [cc, R] using h0
    have hls := hle' (EndingFlag.first_last_of_incidence hrs).2
    have hpr : pt r.1.first ∈ R s.1.last := Triangulation.mem_simplex_iff_weights _ |>.2
      (closedSimplex_mono hls (Triangulation.mem_simplex_iff_weights _ |>.1 (hptR r)))
    have h1 := fun i => hW _ s.1.last.2 _ _ (γ.map incl.continuous) hR i
    funext i
    have h2 := congrFun (hadd _ _ hs0 _ (hptR s) _ hpr) i
    have h3 := congrFun (hadd _ _ hs0 _ hr0 _ hpr) i
    have h4 := h1 i
    rw [Path.map_map] at h4
    have h5 := hg (φ r) (φ s) hsubf γ hγ i
    simp only [B, Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at h2 h3 h4 h5 ⊢
    have h6 : g (φ r) (φ s) i = -W (cc (φ s)) (cc (φ r)) i + θ (cc (φ r)) i - θ (cc (φ s)) i := by
      simp only [cc]
      rw [h4, h5]
      simp only [j, ContinuousMap.coe_comp]
      ring
    linarith
  obtain ⟨ε₀, v₀, hcells⟩ := L.exists_sign_torsion_linkingExponents_eq_alexanderConway hT hs
    (fun n hn => ⟨fun a => by
      obtain ⟨r, hr⟩ := hcbij.2 ⟨n, a⟩
      have := hcdeg r
      rw [hr] at this
      dsimp only at this
      have := r.1.deg_le
      omega⟩) hrr hom hf hg hgadd
  have hsub0 : ∀ {r s : Σ n, Cell (T'.simplex D) n},
      simplexIncidence (face' r.1 r.2) (face' s.1 s.2) ≠ 0 → face' r.1 r.2 ⊆ face' s.1 s.2 :=
    fun h0 => by
      obtain ⟨v, -, e⟩ := exists_erase_of_simplexIncidence_ne_zero h0
      exact e ▸ Finset.erase_subset _ _
  refine ⟨_, inferInstance, fun a => a.1, fun a => face' a.1 a.2, v, φ, g, B, hvinj, hcdeg, hc,
    hgB, hs.isSquareZero_simplexIncidence, fun r t t' s h₁ h₂ h₃ h₄ => ?_, ε₀, v₀, hcells⟩
  rw [hgadd r t s (hsub0 h₁) (hsub0 h₂), hgadd r t' s (hsub0 h₃) (hsub0 h₄)]

open Classical in
/-- **The monomial of the torsion off a full subcomplex of a triangulation.** Let the complement
of the subcomplex on `C` be that of a link, and let `W` be minus the linking values of paths in
the simplices off it, changed by a coboundary `θ`. With the torsions of the flags into the
subcomplex as data, the faces off it twisted by `W` are acyclic exactly where the Alexander–Conway
function does not vanish, and with one sign their torsion is there the monomial of the two sums of
segments times it. -/
theorem exists_sign_torsion_off_eq_exp_mul (h : T.IsFlagSubdivision T' F)
    (C : Finset (Fin T.numVertices)) {o : {s // s ∈ T.complex.faces} → ℤ}
    (hE : IsExactAbove (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
      (fun s => s.1.card - 1) 3 (fun r s => simplexIncidence r.1 s.1) o)
    (hunit : ∀ r s : {s // s ∈ T.complex.faces}, r.1 ⊆ s.1 → s.1.card - 1 = r.1.card - 1 + 1 →
      simplexIncidence r.1 s.1 * simplexIncidence r.1 s.1 = 1)
    (haug : ∀ s : {s // s ∈ T.complex.faces},
      ∑ r : {s // s ∈ T.complex.faces},
        simplexIncidence r.1 s.1 * (if r.1.card - 1 = 0 then 1 else 0) = 0)
    {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hT : L.IsOpenTubeFamily τ) (e : ↥(L.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ)
    (W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ)
    (θ : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ)
    (hW : ∀ s ∈ T.complex.faces, ∀ (x y : ↥(T.simplex C)ᶜ) (γ : Path x y),
      (∀ t, (γ t : M) ∈ T.simplex s) →
      ∀ i, W x y i = -L.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) +
        θ y i - θ x i)
    (pt : {s // s ∈ T.complex.faces} → ↥(T.simplex C)ᶜ)
    (hpt : ∀ f : {s // s ∈ T.complex.faces}, ¬f.1 ⊆ C → (pt f : M) ∈ T.simplex f.1)
    (b : (EndingFlag (fun r s : {s // s ∈ (SmoothTriangulation.toTriangulation T).complex.faces} =>
        r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C) 3) →
      ↥(T.simplex C)ᶜ)
    (hb : ∀ s, (b s : M) ∈ T.simplex s.last.1)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    (comp : {s : (EndingFlag (fun r s : {s // s ∈ (SmoothTriangulation.toTriangulation
        T).complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C) 3) // ¬¬s.first.1 ⊆ C} → κ)
    (hcomp : ∀ r s, EndingFlag.incidence r.1 s.1 ≠ 0 → comp r = comp s)
    (K : κ → ℝ) (hK : ∀ u : Fin L.numComponents → ℂ, (∀ i, exp (2 * u i) ≠ 1) →
      ∀ j (c : {s // comp s = j} → ℂˣ) (a : _ → _ → ℂ)
        (ha : IsSquareZero (fun s : {s // comp s = j} => s.1.1.deg) a),
      (∀ r s, s.1.1.deg = r.1.1.deg + 1 → a r s * c s =
        c r * twist (fun r s : {s // comp s = j} => EndingFlag.incidence r.1.1 s.1.1)
          (fun r s => exponentChar u (-W (b s.1.1) (b r.1.1))) r s) →
      ∃ (h : (ofFaces _ a ha).IsAcyclic) (ε : ℤˣ), h.torsion =
        ((ε : ℤ) : ℂ) * (∏ s, (c s : ℂ) ^ ((-1 : ℤ) ^ (s.1.1.deg + 1))) * (K j : ℂ))
    {f : (Fin L.numComponents → ℂ) → ℂ} (hf : L.IsUnsignedAlexanderConwayFunction f) :
    ∃ ε : ℤˣ, ∀ u : Fin L.numComponents → ℂ, (∀ i, exp (2 * u i) ≠ 1) →
      ∀ hQ : IsSquareZero (fun s : {s : {s // s ∈ T.complex.faces} // ¬s.1 ⊆ C} => s.1.1.card - 1)
        fun r s => (twist (fun r s : {s // s ∈ T.complex.faces} => simplexIncidence r.1 s.1)
          (fun r s => exponentChar u (-W (pt s) (pt r))) r.1 s.1 : ℂ),
      ((ofFaces _ _ hQ).IsAcyclic ↔ f u ≠ 0) ∧ ∀ hF : (ofFaces _ _ hQ).IsAcyclic,
        hF.torsion = ((ε : ℤ) : ℂ) * exp (∑ i,
          ((-(∑ s : (EndingFlag (fun r s : {s // s ∈
              (SmoothTriangulation.toTriangulation T).complex.faces} => r.1 ⊂ s.1)
                (fun s => ¬s.1 ⊆ C) 3), (-1 : ℤ) ^ s.deg • W (pt s.last) (b s)) +
            ∑ s : {f : (EndingFlag (fun r s : {s // s ∈
                (SmoothTriangulation.toTriangulation T).complex.faces} => r.1 ⊂ s.1)
                  (fun s => ¬s.1 ⊆ C) 3) // ¬f.first.1 ⊆ C},
              (-1 : ℤ) ^ s.1.deg • W (pt s.1.first) (b s.1)) i : ℂ) * u i) * f u := by
  obtain ⟨τ', _, deg', simplex, v, φ, g, B, hv, hφ, hsimplex, hgB, hsq, hgadd, hcells⟩ :=
    h.exists_firstFlags_cells C (fun s hs => hE.deg_le ⟨s, hs⟩) hT e W θ hW pt hpt hf
  exact EndingFlag.exists_sign_torsion_faces_eq_exp_mul
    (face := fun s : {s // s ∈ T.complex.faces} => s.1) (dim := fun s => s.1.card - 1)
    (q := fun s => ¬s.1 ⊆ C) Subtype.val_injective
    (fun s => by have := Finset.card_pos.2 (T.complex.isRelLowerSet_faces s.2).1; omega)
    (fun s A hA hne => ⟨⟨A, (T.complex.isRelLowerSet_faces s.2).2 hA hne⟩, rfl⟩) hunit haug hE
    (fun hr hrs hsC => hr (hrs.subset.trans hsC)) W pt b
    (fun s => {y : ↥(T.simplex C)ᶜ | (y : M) ∈ T.simplex s.1})
    (fun hrs y hy => Triangulation.mem_simplex_iff_weights _ |>.2 (closedSimplex_mono hrs.subset
      (Triangulation.mem_simplex_iff_weights _ |>.1 hy)))
    hpt hb (fun s x hx y hy z hz => linkingValues_add hW s.2 hx hy hz)
    comp hcomp K hK hv φ hφ hsimplex g B hgB hf hsq hgadd hcells

open Classical in
/-- Without the data of the flags into the subcomplex, duality gives the faces off it with one
sign some monomial times the Alexander–Conway function as torsion. -/
theorem exists_sign_torsion_off_eq_monomial (h : T.IsFlagSubdivision T' F)
    (C : Finset (Fin T.numVertices)) {o : {s // s ∈ T.complex.faces} → ℤ}
    (hE : IsExactAbove (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
      (fun s => s.1.card - 1) 3 (fun r s => simplexIncidence r.1 s.1) o)
    {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hT : L.IsOpenTubeFamily τ) (e : ↥(L.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ)
    (W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ)
    (θ : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ)
    (hW : ∀ s ∈ T.complex.faces, ∀ (x y : ↥(T.simplex C)ᶜ) (γ : Path x y),
      (∀ t, (γ t : M) ∈ T.simplex s) →
      ∀ i, W x y i = -L.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) +
        θ y i - θ x i)
    (pt : {s // s ∈ T.complex.faces} → ↥(T.simplex C)ᶜ)
    (hpt : ∀ f : {s // s ∈ T.complex.faces}, ¬f.1 ⊆ C → (pt f : M) ∈ T.simplex f.1)
    {f : (Fin L.numComponents → ℂ) → ℂ} (hf : L.IsUnsignedAlexanderConwayFunction f) :
    ∃ (ε : ℤˣ) (k : Fin L.numComponents → ℤ), ∀ u : Fin L.numComponents → ℂ,
      (∀ i, exp (2 * u i) ≠ 1) →
      ∀ hQ : IsSquareZero (fun s : {s : {s // s ∈ T.complex.faces} // ¬s.1 ⊆ C} => s.1.1.card - 1)
        fun r s => (twist (fun r s : {s // s ∈ T.complex.faces} => simplexIncidence r.1 s.1)
          (fun r s => exponentChar u (-W (pt s) (pt r))) r.1 s.1 : ℂ),
      ((ofFaces _ _ hQ).IsAcyclic ↔ f u ≠ 0) ∧ ∀ hF : (ofFaces _ _ hQ).IsAcyclic,
        hF.torsion = ((ε : ℤ) : ℂ) * exp (∑ i, (k i : ℂ) * u i) * f u := by
  obtain ⟨τ', _, deg', simplex, v, φ, g, B, hv, hφ, hsimplex, hgB, hsq, hgadd, hcells⟩ :=
    h.exists_firstFlags_cells C (fun s hs => hE.deg_le ⟨s, hs⟩) hT e W θ hW pt hpt hf
  have hq : ∀ {r s : {s // s ∈ T.complex.faces}}, ¬r.1 ⊆ C → r.1 ⊂ s.1 → ¬s.1 ⊆ C :=
    fun hr hrs hsC => hr (hrs.subset.trans hsC)
  have : IsTrans {s // s ∈ T.complex.faces} fun r s => r.1 ⊂ s.1 :=
    ⟨fun _ _ _ h h' => h.trans h'⟩
  let G : {s // s ∈ T.complex.faces} → {s // s ∈ T.complex.faces} → Fin L.numComponents → ℤ :=
    fun r s => if r = s then 0 else -W (pt s) (pt r)
  have hW₀ : ∀ {x : ↥(T.simplex C)ᶜ} {s}, s ∈ T.complex.faces → (x : M) ∈ T.simplex s →
      W x x = 0 := fun hs hx =>
    add_left_cancel ((linkingValues_add hW hs hx hx hx).trans (add_zero _).symm)
  have hG : ∀ r s, ¬r.1 ⊆ C → G r s = -W (pt s) (pt r) := fun r s hr => by
    by_cases hrs : r = s
    · subst hrs
      simp [G, hW₀ r.2 (hpt r hr)]
    · exact if_neg hrs
  have hmem : ∀ {r s : {s // s ∈ T.complex.faces}}, ¬r.1 ⊆ C → r.1 ⊆ s.1 →
      (pt r : M) ∈ T.simplex s.1 := fun hr hrs => Triangulation.mem_simplex_iff_weights _ |>.2
    (closedSimplex_mono hrs (Triangulation.mem_simplex_iff_weights _ |>.1 (hpt _ hr)))
  have hadd : ∀ {r t s : {s // s ∈ T.complex.faces}}, ¬r.1 ⊆ C → ¬t.1 ⊆ C → ¬s.1 ⊆ C →
      r.1 ⊆ t.1 → t.1 ⊆ s.1 → G r t + G t s = G r s := fun {r t s} hr ht hs hrt hts => by
    rw [hG _ _ hr, hG _ _ ht, hG _ _ hr, ← linkingValues_add hW s.2 (hpt s hs)
      (hmem ht hts) (hmem hr (hrt.trans hts))]
    abel
  have hanti : ∀ {r s : {s // s ∈ T.complex.faces}}, ¬r.1 ⊆ C → ¬s.1 ⊆ C → r.1 ⊆ s.1 →
      W (pt r) (pt s) = -W (pt s) (pt r) := fun {r s} hr hs hrs =>
    eq_neg_of_add_eq_zero_left ((linkingValues_add hW s.2
      (hmem hr hrs) (hpt s hs) (hmem hr hrs)).trans (hW₀ s.2 (hmem hr hrs)))
  have hsub : ∀ {r s : {f : (EndingFlag (fun r s : {s // s ∈
      (SmoothTriangulation.toTriangulation T).complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C) 3) //
      ¬f.first.1 ⊆ C}}, EndingFlag.incidence r.1 s.1 ≠ 0 → s.1.first.1 ⊆ r.1.first.1 := fun h =>
    (EndingFlag.first_last_of_incidence h).1.elim (fun e => e ▸ subset_rfl) fun e => e.subset
  have hD : ∀ u, IsSquareZero (fun r : {f : (EndingFlag
      (fun r s : {s // s ∈ (SmoothTriangulation.toTriangulation T).complex.faces} => r.1 ⊂ s.1)
        (fun s => ¬s.1 ⊆ C) 3) //
      ¬f.first.1 ⊆ C} => r.1.deg) fun r s =>
        (twist EndingFlag.incidence (fun r s => exponentChar u (-G s.first r.first)) r.1 s.1 : ℂ) :=
    fun u => by
    refine ((EndingFlag.isSquareZero_incidence hq : IsSquareZero EndingFlag.deg
      (EndingFlag.incidence : (EndingFlag (fun r s :
          {s // s ∈ (SmoothTriangulation.toTriangulation T).complex.faces} => r.1 ⊂ s.1)
            (fun s => ¬s.1 ⊆ C) 3) → _ → ℤ)).restrict
        (p := fun f => ¬f.first.1 ⊆ C) fun r t s _ hs _ h =>
          EndingFlag.mem_first_of_incidence (p := fun s : {s // s ∈ T.complex.faces} => ¬s.1 ⊆ C)
            hq hs h).twist (w := fun r s : {f : (EndingFlag
                (fun r s : {s // s ∈ (SmoothTriangulation.toTriangulation T).complex.faces} => r.1 ⊂
                  s.1) (fun s => ¬s.1 ⊆ C) 3) //
      ¬f.first.1 ⊆ C} => exponentChar u (-G s.1.first r.1.first)) fun r t t' s h₁ h₂ h₁' h₂' => ?_
    have key : ∀ {t : {f : (EndingFlag (fun r s : {s // s ∈
        (SmoothTriangulation.toTriangulation T).complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C) 3)
          // ¬f.first.1 ⊆ C}},
        EndingFlag.incidence r.1 t.1 ≠ 0 → EndingFlag.incidence t.1 s.1 ≠ 0 →
        exponentChar u (-G t.1.first r.1.first) * exponentChar u (-G s.1.first t.1.first) =
          exponentChar u (-G s.1.first r.1.first) := fun {t} hr hs => by
      rw [← AddChar.map_add_eq_mul, ← hadd s.2 t.2 r.2 (hsub hs) (hsub hr)]
      congr 1
      abel
    rw [key h₁ h₂, key h₁' h₂']
  obtain ⟨ε, k, hk⟩ := EndingFlag.exists_sign_torsion_eq_monomial
    (q := fun s : {s // s ∈ T.complex.faces} => ¬s.1 ⊆ C) (G := G) hE ⟨1, rfl⟩ hq
    (fun r => if_pos rfl)
    (fun r t t' s hr hs h₁ h₂ h₁' h₂' => by
      have key : ∀ {t}, simplexIncidence r.1 t.1 ≠ 0 → simplexIncidence t.1 s.1 ≠ 0 →
          G r t + G t s = G r s := fun h₁ h₂ => by
        have hrt := (hE.lt_of_incidence h₁).subset
        exact hadd hr (fun ht => hr (hrt.trans ht)) hs hrt (hE.lt_of_incidence h₂).subset
      rw [key h₁ h₂, key h₁' h₂'])
    hf hv φ hφ hsimplex g B
    (fun r s hrs => by
      rw [hgB r s hrs, hG _ _ s.2, neg_neg, hanti s.2 r.2 (hsub hrs)]
      abel)
    hD hsq hgadd hcells
  refine ⟨ε, k, fun u hu hQ => ?_⟩
  have he : (fun r s : {s : {s // s ∈ T.complex.faces} // ¬s.1 ⊆ C} =>
      (twist (fun r s : {s // s ∈ T.complex.faces} => simplexIncidence r.1 s.1)
        (fun r s => exponentChar u (-W (pt s) (pt r))) r.1 s.1 : ℂ)) = fun r s =>
      twist (fun r s : {s // s ∈ T.complex.faces} => simplexIncidence r.1 s.1)
        (fun r s => exponentChar u (G r s)) r.1 s.1 :=
    funext₂ fun r s => by simp [twist, hG _ _ r.2]
  have hQ' := he ▸ hQ
  rw [BasedChainComplex.ofFaces_congr hQ hQ' he]
  obtain ⟨h₁, h₂⟩ := hk u hu hQ'
  refine ⟨h₁, fun hF => ?_⟩
  have h₃ := h₂ hF
  convert h₃ using 2

end SmoothTriangulation.IsFlagSubdivision

end Canon

end
