/-
A triangulated part of a surface replaced at the end of a triangulated cylinder.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.Proofs.FullEnds
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.CollapsedReplacement
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.Proofs.PrescribedTarget

/-!
# Replacing a triangulated part

Two triangulations `U`, `U'` of a surface `A` have the triangulations `T`, `T'` of an embedded
part `S` inside and agree off it: they have one family of kept simplices at the same places, the
kept vertices off the part on one side of all of its vertices.  A triangulated cylinder over the
part from `T` to `T'` then gives a triangulated cylinder over `A` from `U` to `U'` whose relative
complex is the partial composite of a cylinder from `U` to `U` and of the replacement.  Nothing
is assumed on the boundary of `A`.

## Main results

* `exists_cylinder_full_self`: a cylinder from `U` to `U` meeting the part only in its simplices.
* `exists_replaced_square`: **the square.**
-/

open scoped Manifold ContDiff
open Set Function Manifold BordismB TuraevViro TuraevViro.Excision

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {N P : ClosedOrientedManifold 1} {reversed : Bool} {ι ι' : Type}
  {p : ι → N.carrier} {p' : ι' → P.carrier}
  {S : BordismB (ClosedOrientedManifold.empty 1) N}
  {A : BordismB (ClosedOrientedManifold.empty 1) P}
  {T T' : SurfaceTriangulation reversed S p} {U U' : SurfaceTriangulation reversed A p'}
  {e : Fin T.triangulation.numVertices → Fin U.triangulation.numVertices}
  {e' : Fin T'.triangulation.numVertices → Fin U'.triangulation.numVertices}

/-- **A cylinder from a triangulation to itself that meets a full part only in its simplices.** -/
theorem exists_cylinder_full_self (hno : U.HaveNoCommonChord U)
    (hTU : ∀ u : Finset (Fin T.triangulation.numVertices),
      u.image e ∈ U.triangulation.faces → u ∈ T.triangulation.faces) :
    ∃ Z : CobordismTriangulation (TwoBordism.cylinder A) U U,
      ∀ u : Finset (Fin T.triangulation.numVertices),
        u.image (Z.relative.target ∘ e) ∈ Z.triangulation.faces → u ∈ T.triangulation.faces := by
  obtain ⟨Z₀⟩ := nonempty_cobordismTriangulation (TwoBordism.cylinder A)
    (SurfaceTriangulation.AgreeOnCircles.refl U) hno
  obtain ⟨Z, hZ⟩ := exists_isEndFull Z₀
  refine ⟨Z, fun u hu => hTU u ?_⟩
  rw [← Finset.image_image] at hu
  rcases hZ _ hu fun v hv => by
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hv
    exact Or.inr ⟨z, rfl⟩ with ⟨b, hb, hbe⟩ | ⟨b, hb, hbe⟩
  · -- a vertex of both ends is one vertex on the circles
    have hsame : ∀ x y, Z.relative.source x = Z.relative.target y → x = y := fun x y hxy => by
      obtain ⟨zx, hzx⟩ := exists_carrier_eq (Finset.singleton_nonempty x)
      obtain ⟨zy, hzy⟩ := exists_carrier_eq (Finset.singleton_nonempty y)
      have hx : (zx : Fin U.triangulation.numVertices → ℝ) ∈
          U.triangulation.complex.stdRealization :=
        (mem_stdRealization_iff _ _).2 (hzx ▸ U.triangulation.singleton_mem x)
      have hy : (zy : Fin U.triangulation.numVertices → ℝ) ∈
          U.triangulation.complex.stdRealization :=
        (mem_stdRealization_iff _ _).2 (hzy ▸ U.triangulation.singleton_mem y)
      have hmap : stdSimplex.map Z.relative.source zx = stdSimplex.map Z.relative.target zy :=
        eq_of_carrier_eq_singleton (v := Z.relative.target y)
          (by rw [carrier_map Z.relative.source_strictMono.injective, hzx,
            Finset.image_singleton, hxy])
          (by rw [carrier_map Z.relative.target_strictMono.injective, hzy,
            Finset.image_singleton])
      have hp := ((Z.source_point zx hx (map_mem_stdRealization
          Z.relative.source_strictMono.injective Z.relative.image_source_mem hx)).symm.trans
        (congrArg Z.triangulation.toHomeomorph (Subtype.ext
          (congrArg (fun w : stdSimplex ℝ (Fin Z.triangulation.numVertices) => w.1) hmap)))).trans
        (Z.target_point zy hy (map_mem_stdRealization
          Z.relative.target_strictMono.injective Z.relative.image_target_mem hy))
      rw [zero_eq_halfLineMk] at hp
      obtain ⟨w, hw, hw'⟩ := (mk_sourceCollar_eq_mk_targetCollar_iff _ _ _).1 hp
      have hzz := congrArg carrier (eq_of_point_eq U.triangulation (hw.trans hw'.symm))
      rw [hzx, hzy] at hzz
      exact Finset.singleton_inj.1 hzz
    convert hb using 1
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 (hbe.ge (Finset.mem_image_of_mem _ hy))
      exact hsame x y hxy ▸ hx
    · intro hy
      obtain ⟨y', hy', hyy⟩ := Finset.mem_image.1 (hbe.le (Finset.mem_image_of_mem _ hy))
      exact (hsame y y' hyy.symm).symm ▸ hy'
  · rwa [← Finset.image_injective Z.relative.target_strictMono.injective hbe]

variable {n : ℕ} {F : Set (Finset (Fin n))} {iR : Fin n → Fin U.triangulation.numVertices}
  {iR' : Fin n → Fin U'.triangulation.numVertices} {Y : Type} [TopologicalSpace Y]
  {V : TriangulationB Y} {κ : A.carrier → Y}
  {kT : Fin T'.triangulation.numVertices → Fin V.numVertices}
  {kR : Fin n → Fin V.numVertices}

/-- **The vertices of a surface made of a part and kept simplices in a larger triangulation.** -/
theorem exists_vertex_map_of_cover (he' : StrictMono e') (hiR' : StrictMono iR')
    (he'p : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (_hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map e' x : Fin U'.triangulation.numVertices → ℝ) ∈
        U'.triangulation.complex.stdRealization),
      ∃ hV : (stdSimplex.map kT x : Fin V.numVertices → ℝ) ∈ V.complex.stdRealization,
        V.toHomeomorph ⟨_, hV⟩ = κ (U'.triangulation.toHomeomorph ⟨_, hy⟩))
    (hiR'p : ∀ (x : stdSimplex ℝ (Fin n)), carrier x ∈ F →
      ∀ hy : (stdSimplex.map iR' x : Fin U'.triangulation.numVertices → ℝ) ∈
          U'.triangulation.complex.stdRealization,
        ∃ hV : (stdSimplex.map kR x : Fin V.numVertices → ℝ) ∈ V.complex.stdRealization,
          V.toHomeomorph ⟨_, hV⟩ = κ (U'.triangulation.toHomeomorph ⟨_, hy⟩))
    (hcover : ∀ c ∈ U'.triangulation.faces,
      (∃ u ∈ T'.triangulation.faces, u.image e' = c) ∨ ∃ r ∈ F, r.image iR' = c)
    (hFv : ∀ x, {x} ∈ F) (hkT : StrictMono kT) (hkR : StrictMono kR)
    (hside : ∀ x, iR' x ∉ range e' → ∀ z,
      (iR' x < e' z → kR x < kT z) ∧ (e' z < iR' x → kT z < kR x)) :
    ∃ k : Fin U'.triangulation.numVertices → Fin V.numVertices, StrictMono k ∧
      (∀ z, k (e' z) = kT z) ∧ (∀ x, k (iR' x) = kR x) ∧
      ∀ (x : stdSimplex ℝ (Fin U'.triangulation.numVertices))
        (hx : (x : Fin U'.triangulation.numVertices → ℝ) ∈
          U'.triangulation.complex.stdRealization),
        ∃ hy : (stdSimplex.map k x : Fin V.numVertices → ℝ) ∈ V.complex.stdRealization,
          V.toHomeomorph ⟨_, hy⟩ = κ (U'.triangulation.toHomeomorph ⟨_, hx⟩) := by
  classical
  have hcov : ∀ v, v ∈ range e' ∨ v ∈ range iR' := fun v => by
    rcases hcover {v} (U'.triangulation.singleton_mem v) with ⟨u, -, hu⟩ | ⟨r, -, hr⟩
    · obtain ⟨z, -, hz⟩ := Finset.mem_image.1 (hu.ge (Finset.mem_singleton_self v))
      exact Or.inl ⟨z, hz⟩
    · obtain ⟨z, -, hz⟩ := Finset.mem_image.1 (hr.ge (Finset.mem_singleton_self v))
      exact Or.inr ⟨z, hz⟩
  have hcons : ∀ t x, e' t = iR' x → kT t = kR x := fun t x htx => by
    obtain ⟨z, hzc⟩ := exists_carrier_eq (Finset.singleton_nonempty t)
    obtain ⟨z', hz'c⟩ := exists_carrier_eq (Finset.singleton_nonempty x)
    have hz : (z : Fin T'.triangulation.numVertices → ℝ) ∈
        T'.triangulation.complex.stdRealization :=
      (mem_stdRealization_iff _ _).2 (hzc ▸ T'.triangulation.singleton_mem t)
    have heq : stdSimplex.map e' z = stdSimplex.map iR' z' := eq_of_carrier_eq_singleton
      (v := e' t) (by rw [carrier_map he'.injective, hzc, Finset.image_singleton])
      (by rw [carrier_map hiR'.injective, hz'c, Finset.image_singleton, htx])
    have hu : (stdSimplex.map e' z : Fin U'.triangulation.numVertices → ℝ) ∈
        U'.triangulation.complex.stdRealization := (mem_stdRealization_iff _ _).2 (by
      rw [carrier_map he'.injective, hzc, Finset.image_singleton]
      exact U'.triangulation.singleton_mem _)
    obtain ⟨hy, hpy⟩ := he'p z hz hu
    obtain ⟨hy', hpy'⟩ := hiR'p z' (hz'c ▸ hFv x) (heq ▸ hu)
    have hb : U'.triangulation.toHomeomorph ⟨_, hu⟩ =
        U'.triangulation.toHomeomorph ⟨_, heq ▸ hu⟩ := congrArg U'.triangulation.toHomeomorph
      (Subtype.ext (congrArg (fun w : stdSimplex ℝ _ => w.1) heq))
    have h := congrArg carrier (eq_of_point_eq V (hpy.trans ((congrArg κ hb).trans hpy'.symm)))
    rw [carrier_map hkT.injective, carrier_map hkR.injective, hzc, hz'c, Finset.image_singleton,
      Finset.image_singleton, Finset.singleton_inj] at h
    exact h
  let k : Fin U'.triangulation.numVertices → Fin V.numVertices := fun v =>
    if h : v ∈ range e' then kT h.choose else kR ((hcov v).resolve_left h).choose
  have hkE : ∀ z, k (e' z) = kT z := fun z => by
    have h : e' z ∈ range e' := ⟨z, rfl⟩
    simp only [k, dif_pos h]
    exact congrArg kT (he'.injective h.choose_spec)
  have hkI : ∀ x, k (iR' x) = kR x := fun x => by
    by_cases h : iR' x ∈ range e'
    · obtain ⟨z, hz⟩ := h
      rw [← hz, hkE]
      exact hcons z x hz
    · simp only [k, dif_neg h]
      exact congrArg kR (hiR'.injective ((hcov (iR' x)).resolve_left h).choose_spec)
  refine ⟨k, fun u v huv => ?_, hkE, hkI, fun x hx => ?_⟩
  · by_cases hu : u ∈ range e'
    · obtain ⟨u, rfl⟩ := hu
      by_cases hv : v ∈ range e'
      · obtain ⟨v, rfl⟩ := hv
        rw [hkE, hkE]
        exact hkT (he'.lt_iff_lt.1 huv)
      · obtain ⟨v, rfl⟩ := (hcov v).resolve_left hv
        rw [hkE, hkI]
        exact (hside v hv u).2 huv
    · obtain ⟨u, rfl⟩ := (hcov u).resolve_left hu
      rw [hkI]
      by_cases hv : v ∈ range e'
      · obtain ⟨v, rfl⟩ := hv
        rw [hkE]
        exact (hside u hu v).1 huv
      · obtain ⟨v, rfl⟩ := (hcov v).resolve_left hv
        rw [hkI]
        exact hkR (hiR'.lt_iff_lt.1 huv)
  · rcases hcover _ ((mem_stdRealization_iff _ x).1 hx) with ⟨u, hu, hue⟩ | ⟨r, hr, hre⟩
    · obtain ⟨z, hzu, rfl⟩ := exists_map_eq_of_carrier he'.injective hue.symm
      obtain ⟨hy, hp⟩ := he'p z ((mem_stdRealization_iff _ _).2 (hzu ▸ hu)) hx
      rw [stdSimplex.map_comp_apply, show k ∘ e' = kT from funext hkE]
      exact ⟨hy, hp⟩
    · obtain ⟨z, hzr, rfl⟩ := exists_map_eq_of_carrier hiR'.injective hre.symm
      obtain ⟨hy, hp⟩ := hiR'p z (hzr ▸ hr) hx
      rw [stdSimplex.map_comp_apply, show k ∘ iR' = kR from funext hkI]
      exact ⟨hy, hp⟩

variable {a : S.carrier → A.carrier}

/-- **The square of a replacement of a part.**  The cylinder from `U` ends in `U'`, is the
partial composite of a cylinder from `U` to `U` and of the replacement, keeps the kept vertices
and swaps the parts. -/
theorem exists_replaced_square (hac : Continuous a) (hai : Injective a)
    (hloc : ∀ q, (𝓡∂ (1 + 1)).IsInteriorPoint q →
      IsLocalDiffeomorphAt (𝓡∂ (1 + 1)) (𝓡∂ (1 + 1)) ∞ a q ∧
        S.orientation.PreservesAt A.orientation a q)
    (K : CobordismTriangulation (TwoBordism.cylinder S) T T') (hno : U.HaveNoCommonChord U)
    (he : StrictMono e) (heU : ∀ s ∈ T.triangulation.faces, s.image e ∈ U.triangulation.faces)
    (hep : ∀ (x : stdSimplex ℝ (Fin T.triangulation.numVertices))
      (hx : (x : Fin T.triangulation.numVertices → ℝ) ∈ T.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map e x : Fin U.triangulation.numVertices → ℝ) ∈
        U.triangulation.complex.stdRealization),
      U.triangulation.toHomeomorph ⟨_, hy⟩ = a (T.triangulation.toHomeomorph ⟨_, hx⟩))
    (hTU : ∀ u : Finset (Fin T.triangulation.numVertices),
      u.image e ∈ U.triangulation.faces → u ∈ T.triangulation.faces)
    (he' : StrictMono e')
    (he'U : ∀ s ∈ T'.triangulation.faces, s.image e' ∈ U'.triangulation.faces)
    (he'p : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈ T'.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map e' x : Fin U'.triangulation.numVertices → ℝ) ∈
        U'.triangulation.complex.stdRealization),
      U'.triangulation.toHomeomorph ⟨_, hy⟩ = a (T'.triangulation.toHomeomorph ⟨_, hx⟩))
    (hFv : ∀ x, {x} ∈ F) (hiR : StrictMono iR) (hiR' : StrictMono iR')
    (hFU : ∀ r ∈ F, r.image iR ∈ U.triangulation.faces)
    (hFU' : ∀ r ∈ F, r.image iR' ∈ U'.triangulation.faces)
    (hFp : ∀ (x : stdSimplex ℝ (Fin n)), carrier x ∈ F →
      ∀ (hy : (stdSimplex.map iR x : Fin U.triangulation.numVertices → ℝ) ∈
          U.triangulation.complex.stdRealization)
        (hy' : (stdSimplex.map iR' x : Fin U'.triangulation.numVertices → ℝ) ∈
          U'.triangulation.complex.stdRealization),
        U'.triangulation.toHomeomorph ⟨_, hy'⟩ = U.triangulation.toHomeomorph ⟨_, hy⟩ ∧
          ∀ s, (𝓡∂ (1 + 1)).IsInteriorPoint s →
            a s ≠ U.triangulation.toHomeomorph ⟨_, hy⟩)
    (hcover : ∀ c ∈ U.triangulation.faces,
      (∃ u ∈ T.triangulation.faces, u.image e = c) ∨ ∃ r ∈ F, r.image iR = c)
    (hcover' : ∀ c ∈ U'.triangulation.faces,
      (∃ u ∈ T'.triangulation.faces, u.image e' = c) ∨ ∃ r ∈ F, r.image iR' = c)
    (hside : ∀ x, iR' x ∉ range e' → ∀ z, (iR' x < e' z ∧ ∀ z₀, iR x < e z₀) ∨
      (e' z < iR' x ∧ ∀ z₀, e z₀ < iR x)) :
    ∃ (Z : CobordismTriangulation (TwoBordism.cylinder A) U U)
      (K₁ : CobordismTriangulation (TwoBordism.cylinder A) U U') (m : ℕ)
      (M : PreAbstractSimplicialComplex (Fin m))
      (q : Fin U.triangulation.numVertices → Fin m)
      (q' : Fin U'.triangulation.numVertices → Fin m)
      (g : Fin K.triangulation.numVertices → Fin m)
      (hrep : IsReplacement K.relative U.closure U'.closure M e e' q q' g)
      (f : Fin Z.triangulation.numVertices → Fin K₁.triangulation.numVertices)
      (pM : Fin m → Fin K₁.triangulation.numVertices),
      IsPartialComposite K₁.relative Z.relative hrep f pM ∧
      (∀ x, q (iR x) = q' (iR' x)) ∧
      IsPartSwap T.triangulation.complex.toPreAbstractSimplicialComplex
        {s | T.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) s}
        T'.triangulation.complex.toPreAbstractSimplicialComplex
        {s | T'.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) s}
        U.triangulation.complex.toPreAbstractSimplicialComplex
        {s | U.triangulation.IsPositiveOrdering (orientBy reversed A.orientation) s}
        U'.triangulation.complex.toPreAbstractSimplicialComplex
        {s | U'.triangulation.IsPositiveOrdering (orientBy reversed A.orientation) s}
        K.triangulation.complex.toPreAbstractSimplicialComplex M e e' K.relative.source
        K.relative.target q q' g := by
  classical
  obtain ⟨Φ, Φ', φ, φ', hc, hc', hi, hi', hφ, hφ', hcov, hmeet, hsrc, htgtA, htgtS, hI, hI'⟩ :=
    exists_collapsed_replacement_maps a hac hai hloc
  obtain ⟨Z, hZ⟩ := exists_cylinder_full_self (e := e) hno hTU
  obtain ⟨V, f, g, hpush, hV, hZK, hKK, hpf, hpg, hlt⟩ := exists_union_triangulation K Z he heU
    hep (fun u hu _ => hZ u hu) hc hc' hi hi' hφ hφ' hcov hmeet hI hI'
  let κ : A.carrier → (TwoBordism.cylinder A).Collapsed :=
    fun b => Quot.mk _ ((TwoBordism.cylinder A).targetCollar (halfLineMk 0, b))
  have hκ : Injective κ := injective_mk_targetCollar _
  have hA' : ∀ s ∈ Z.triangulation.faces, s.image f ∈ V.faces := hpush.image_inl_mem
  have hB' : ∀ s ∈ K.triangulation.faces, s.image g ∈ V.faces := hpush.image_inr_mem
  have hsm : StrictMono (f ∘ Z.relative.source) :=
    hpush.strictMono_inl.comp Z.relative.source_strictMono
  have hfU : StrictMono (f ∘ Z.relative.target) :=
    hpush.strictMono_inl.comp Z.relative.target_strictMono
  -- the three ends
  have hs₀ : ∀ (x : stdSimplex ℝ (Fin U.triangulation.numVertices))
      (hx : (x : Fin U.triangulation.numVertices → ℝ) ∈ U.triangulation.complex.stdRealization)
      (hy : (stdSimplex.map (f ∘ Z.relative.source) x : Fin V.numVertices → ℝ) ∈
        V.complex.stdRealization),
      V.toHomeomorph ⟨_, hy⟩ = Quot.mk _
        ((TwoBordism.cylinder A).sourceCollar (⟨0, le_rfl⟩,
          U.triangulation.toHomeomorph ⟨_, hx⟩)) := fun x hx hy => by
    have hm := map_mem_stdRealization (K := U.triangulation.complex)
      (L := Z.triangulation.complex) Z.relative.source_strictMono.injective
      Z.relative.image_source_mem hx
    refine Eq.trans ?_ ((hpf _ hm (by rwa [stdSimplex.map_comp_apply])).trans
      ((congrArg Φ (Z.source_point x hx hm)).trans (by rw [zero_eq_halfLineMk]; exact hsrc _)))
    exact congrArg V.toHomeomorph (Subtype.ext (congrArg
      (fun w : stdSimplex ℝ (Fin V.numVertices) => w.1) (stdSimplex.map_comp_apply _ _ _).symm))
  have hU₁ : ∀ (x : stdSimplex ℝ (Fin U.triangulation.numVertices))
      (hx : (x : Fin U.triangulation.numVertices → ℝ) ∈ U.triangulation.complex.stdRealization),
      ∃ hy : (stdSimplex.map (f ∘ Z.relative.target) x : Fin V.numVertices → ℝ) ∈
          V.complex.stdRealization,
        V.toHomeomorph ⟨_, hy⟩ = Φ (Quot.mk _ ((TwoBordism.cylinder A).targetCollar
          (halfLineMk 0, U.triangulation.toHomeomorph ⟨_, hx⟩))) := fun x hx => by
    rw [← stdSimplex.map_comp_apply]
    have hm := map_mem_stdRealization (K := U.triangulation.complex)
      (L := Z.triangulation.complex) Z.relative.target_strictMono.injective
      Z.relative.image_target_mem hx
    exact ⟨map_mem_stdRealization hpush.strictMono_inl.injective hA' hm,
      (hpf _ hm _).trans (congrArg Φ ((Z.target_point x hx hm).trans (by rw [zero_eq_halfLineMk])))⟩
  have hT₁ : ∀ (x : stdSimplex ℝ (Fin T'.triangulation.numVertices))
      (hx : (x : Fin T'.triangulation.numVertices → ℝ) ∈
        T'.triangulation.complex.stdRealization),
      ∃ hy : (stdSimplex.map (g ∘ K.relative.target) x : Fin V.numVertices → ℝ) ∈
          V.complex.stdRealization,
        V.toHomeomorph ⟨_, hy⟩ = κ (a (T'.triangulation.toHomeomorph ⟨_, hx⟩)) := fun x hx => by
    rw [← stdSimplex.map_comp_apply]
    have hm := map_mem_stdRealization (K := T'.triangulation.complex)
      (L := K.triangulation.complex) K.relative.target_strictMono.injective
      K.relative.image_target_mem hx
    exact ⟨map_mem_stdRealization hpush.strictMono_inr.injective hB' hm,
      (hpg _ hm _).trans ((congrArg Φ' ((K.target_point x hx hm).trans
        (by rw [zero_eq_halfLineMk]))).trans (htgtS _))⟩
  -- the vertices of `U'`
  obtain ⟨k, hk, hkE, hkI, hpk⟩ := exists_vertex_map_of_cover (V := V) (κ := κ)
    (kT := g ∘ K.relative.target) (kR := f ∘ Z.relative.target ∘ iR) (F := F) he' hiR'
    (fun x hx hy => by
      obtain ⟨hV, hp⟩ := hT₁ x hx
      exact ⟨hV, hp.trans (congrArg κ (he'p x hx hy).symm)⟩)
    (fun x hxF hy' => by
      have hy : (stdSimplex.map iR x : Fin U.triangulation.numVertices → ℝ) ∈
          U.triangulation.complex.stdRealization :=
        (mem_stdRealization_iff _ _).2 (by rw [carrier_map hiR.injective]; exact hFU _ hxF)
      obtain ⟨hV, hp⟩ := hU₁ _ hy
      obtain ⟨hsame, hout⟩ := hFp x hxF hy hy'
      have heq : (stdSimplex.map (f ∘ Z.relative.target) (stdSimplex.map iR x) :
            Fin V.numVertices → ℝ) = stdSimplex.map (f ∘ Z.relative.target ∘ iR) x :=
        congrArg (fun w : stdSimplex ℝ (Fin V.numVertices) => (w : Fin V.numVertices → ℝ))
          (stdSimplex.map_comp_apply iR (f ∘ Z.relative.target) x)
      exact ⟨heq ▸ hV, (congrArg V.toHomeomorph (Subtype.ext heq.symm)).trans
        (hp.trans ((htgtA _ hout).trans (congrArg κ hsame.symm)))⟩)
    hcover' hFv (hpush.strictMono_inr.comp K.relative.target_strictMono)
    (hfU.comp hiR) fun x hx z => by
      have hpos : 0 < T.triangulation.numVertices := by
        obtain ⟨zt, hzt⟩ := exists_carrier_eq (Finset.singleton_nonempty z)
        obtain ⟨y, -⟩ := T.triangulation.toHomeomorph.surjective
          (T'.triangulation.toHomeomorph ⟨_, (mem_stdRealization_iff T'.triangulation.complex zt).2
            (hzt ▸ T'.triangulation.singleton_mem z)⟩)
        obtain ⟨v, -⟩ := carrier_nonempty
          (⟨y.1, T.triangulation.complex.realization_subset_stdSimplex y.2⟩ :
            stdSimplex ℝ (Fin T.triangulation.numVertices))
        exact v.pos
      rcases hside x hx z with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨fun _ => (hlt _ _).1 fun z₀ => Z.relative.target_strictMono (h₂ z₀),
          fun h => absurd h h₁.asymm⟩
      · exact ⟨fun h => absurd h h₁.asymm,
          fun _ => (hlt _ _).2 hpos fun z₀ => Z.relative.target_strictMono (h₂ z₀)⟩
  -- a simplex of `U` outside the part is kept
  have hkeep : ∀ t ∈ U.triangulation.faces, (∀ u ∈ T.triangulation.faces, u.image e ≠ t) →
      ∃ r ∈ F, r.image iR = t ∧
        (r.image iR').image k = t.image (f ∘ Z.relative.target) := fun t ht hout => by
    rcases hcover t ht with ⟨u, hu, hue⟩ | ⟨r, hr, rfl⟩
    · exact absurd hue (hout u hu)
    · refine ⟨r, hr, rfl, ?_⟩
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun x _ => hkI x
  have hk' : ∀ s ∈ U'.triangulation.faces,
      (∃ u ∈ T'.triangulation.faces, u.image e' = s) ∨
        ∃ t ∈ U.triangulation.faces, t.image (f ∘ Z.relative.target) = s.image k := fun s hs => by
    rcases hcover' s hs with hu | ⟨r, hr, rfl⟩
    · exact Or.inl hu
    · refine Or.inr ⟨r.image iR, hFU r hr, ?_⟩
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun x _ => (hkI x).symm
  have hkfaces : ∀ s ∈ U'.triangulation.faces, s.image k ∈ V.faces := fun s hs => by
    obtain ⟨x, hxc⟩ := exists_carrier_eq (U'.triangulation.nonempty_of_mem s hs)
    obtain ⟨hy, -⟩ := hpk x ((mem_stdRealization_iff _ _).2 (hxc ▸ hs))
    rw [← hxc, ← carrier_map hk.injective]
    exact (mem_stdRealization_iff _ _).1 hy
  -- the union of `U` and the cobordism
  let sM := Finset.univ.image (f ∘ Z.relative.target) ∪ Finset.univ.image g
  let o := sM.orderIsoOfFin rfl
  have hmq : ∀ x, f (Z.relative.target x) ∈ sM := fun x =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem (f ∘ Z.relative.target) (Finset.mem_univ x))
  have hmg : ∀ x, g x ∈ sM := fun x =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem g (Finset.mem_univ x))
  have hmk : ∀ v, k v ∈ sM := fun v => by
    rcases hcover' {v} (U'.triangulation.singleton_mem v) with ⟨u, -, hu⟩ | ⟨r, -, hr⟩
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (hu.ge (Finset.mem_singleton_self v))
      exact hkE z ▸ hmg _
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 (hr.ge (Finset.mem_singleton_self v))
      exact hkI z ▸ hmq _
  let q : Fin U.triangulation.numVertices → Fin sM.card := fun x => o.symm ⟨_, hmq x⟩
  let g' : Fin K.triangulation.numVertices → Fin sM.card := fun x => o.symm ⟨_, hmg x⟩
  let q' : Fin U'.triangulation.numVertices → Fin sM.card := fun x => o.symm ⟨_, hmk x⟩
  let pM : Fin sM.card → Fin V.numVertices := fun x => (o x).1
  have hpM : StrictMono pM := fun x y hxy => o.strictMono hxy
  have hq : ∀ x, pM (q x) = f (Z.relative.target x) := fun x =>
    congrArg Subtype.val (o.apply_symm_apply _)
  have hg : ∀ x, pM (g' x) = g x := fun x => congrArg Subtype.val (o.apply_symm_apply _)
  have hq' : ∀ x, pM (q' x) = k x := fun x => congrArg Subtype.val (o.apply_symm_apply _)
  have hgm : StrictMono g' := fun x y hxy =>
    hpM.lt_iff_lt.1 (by rw [hg, hg]; exact hpush.strictMono_inr hxy)
  have hqi : ∀ t : Finset (Fin U.triangulation.numVertices),
      (t.image q).image pM = t.image (f ∘ Z.relative.target) := fun t => by
    rw [Finset.image_image]
    exact Finset.image_congr fun x _ => hq x
  have hgi : ∀ t : Finset (Fin K.triangulation.numVertices),
      (t.image g').image pM = t.image g := fun t => by
    rw [Finset.image_image]
    exact Finset.image_congr fun x _ => hg x
  have hq'i : ∀ t : Finset (Fin U'.triangulation.numVertices),
      (t.image q').image pM = t.image k := fun t => by
    rw [Finset.image_image]
    exact Finset.image_congr fun x _ => hq' x
  let M : PreAbstractSimplicialComplex (Fin sM.card) :=
    ⟨{r | (∃ t ∈ U.triangulation.faces, t.image q = r) ∨
      ∃ t ∈ K.triangulation.faces, t.image g' = r}, by
      rintro r (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · refine ⟨(U.triangulation.nonempty_of_mem t ht).image q, fun u hu hne => ?_⟩
        obtain ⟨v, hv, rfl⟩ := Finset.subset_image_iff.1 hu
        exact Or.inl
          ⟨v, U.triangulation.down_closed t ht v hv (Finset.image_nonempty.1 hne), rfl⟩
      · refine ⟨(K.triangulation.nonempty_of_mem t ht).image g', fun u hu hne => ?_⟩
        obtain ⟨v, hv, rfl⟩ := Finset.subset_image_iff.1 hu
        exact Or.inr
          ⟨v, K.triangulation.down_closed t ht v hv (Finset.image_nonempty.1 hne), rfl⟩⟩
  have hMv : ∀ x : Fin sM.card, {x} ∈ M.faces := fun x => by
    rcases Finset.mem_union.1 (o x).2 with hx | hx <;> obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hx
    · exact Or.inl ⟨{y}, U.triangulation.singleton_mem y,
        by simp [show q y = x from hpM.injective ((hq y).trans hy)]⟩
    · exact Or.inr ⟨{y}, K.triangulation.singleton_mem y,
        by simp [show g' y = x from hpM.injective ((hg y).trans hy)]⟩
  -- a simplex of `U` shared with the cobordism is one of the part
  have hshared : ∀ t ∈ U.triangulation.faces, ∀ t' ∈ K.triangulation.faces,
      t.image (f ∘ Z.relative.target) = t'.image g →
        ∃ u ∈ T.triangulation.faces, u.image e = t := fun t ht t' ht' heq => by
    rw [← Finset.image_image] at heq
    obtain ⟨u, hu, hue⟩ := hpush.common _ (Z.relative.image_target_mem t ht) t' ht' heq
    exact ⟨u, hu, Finset.image_injective Z.relative.target_strictMono.injective
      (by rw [Finset.image_image, hue])⟩
  have hleft : IsPushout T.triangulation.complex.toPreAbstractSimplicialComplex
      U.triangulation.complex.toPreAbstractSimplicialComplex
      K.triangulation.complex.toPreAbstractSimplicialComplex M e K.relative.source q g' :=
    { strictMono_left := he
      strictMono_right := K.relative.source_strictMono
      strictMono_inl := fun x y hxy => hpM.lt_iff_lt.1 (by rw [hq, hq]; exact hfU hxy)
      strictMono_inr := hgm
      image_left_mem := heU
      image_right_mem := fun u hu => K.relative.image_source_mem u hu
      comp_eq := fun x => hpM.injective ((hq _).trans ((hpush.comp_eq x).trans (hg _).symm))
      faces_iff := fun _ => Iff.rfl
      common := fun t ht t' ht' heq => hshared t ht t' ht' (by rw [← hqi, heq, hgi])
      singleton_mem_left := U.triangulation.singleton_mem
      singleton_mem_right := K.triangulation.singleton_mem
      singleton_mem := hMv }
  have hright : IsPushout T'.triangulation.complex.toPreAbstractSimplicialComplex
      U'.triangulation.complex.toPreAbstractSimplicialComplex
      K.triangulation.complex.toPreAbstractSimplicialComplex M e' K.relative.target q' g' :=
    { strictMono_left := he'
      strictMono_right := K.relative.target_strictMono
      strictMono_inl := fun x y hxy => hpM.lt_iff_lt.1 (by rw [hq', hq']; exact hk hxy)
      strictMono_inr := hgm
      image_left_mem := he'U
      image_right_mem := fun u hu => K.relative.image_target_mem u hu
      comp_eq := fun x => hpM.injective ((hq' _).trans ((hkE x).trans (hg _).symm))
      faces_iff := fun r => by
        constructor
        · rintro (⟨t, ht, rfl⟩ | hr)
          · by_cases hin : ∃ u ∈ T.triangulation.faces, u.image e = t
            · obtain ⟨u, hu, rfl⟩ := hin
              refine Or.inr ⟨_, K.relative.image_source_mem u hu, ?_⟩
              rw [Finset.image_image, Finset.image_image]
              exact Finset.image_congr fun x _ => (hleft.comp_eq x).symm
            · obtain ⟨r, hr, -, hrk⟩ := hkeep t ht fun u hu hue => hin ⟨u, hu, hue⟩
              refine Or.inl ⟨_, hFU' r hr, Finset.image_injective hpM.injective ?_⟩
              rw [hq'i, hqi, hrk]
          · exact Or.inr hr
        · rintro (⟨t, ht, rfl⟩ | hr)
          · rcases hk' t ht with ⟨u, hu, rfl⟩ | ⟨t₀, ht₀, htt⟩
            · refine Or.inr ⟨_, K.relative.image_target_mem u hu,
                Finset.image_injective hpM.injective ?_⟩
              rw [hgi, hq'i, Finset.image_image, Finset.image_image]
              exact Finset.image_congr fun x _ => (hkE x).symm
            · refine Or.inl ⟨t₀, ht₀, Finset.image_injective hpM.injective ?_⟩
              rw [hqi, hq'i, htt]
          · exact Or.inr hr
      common := fun t ht t' ht' heq => by
        have heq' : t.image k = t'.image g := by rw [← hq'i, heq, hgi]
        obtain ⟨x, hxt⟩ := exists_carrier_eq (U'.triangulation.nonempty_of_mem t ht)
        have hx : (x : Fin U'.triangulation.numVertices → ℝ) ∈
            U'.triangulation.complex.stdRealization := (mem_stdRealization_iff _ _).2 (hxt ▸ ht)
        obtain ⟨y, hyt, hyx⟩ := exists_map_eq_of_carrier hpush.strictMono_inr.injective
          (show carrier (stdSimplex.map k x) = t'.image g by
            rw [carrier_map hk.injective, hxt, heq'])
        have hy : (y : Fin K.triangulation.numVertices → ℝ) ∈
            K.triangulation.complex.stdRealization := (mem_stdRealization_iff _ _).2 (hyt ▸ ht')
        have hq : ∃ s, a s = U'.triangulation.toHomeomorph ⟨_, hx⟩ := by
          by_contra hno'
          push Not at hno'
          obtain ⟨hV, hp⟩ := hpk x hx
          have hV' := map_mem_stdRealization (L := V.complex) hpush.strictMono_inr.injective hB' hy
          have he₂ : V.toHomeomorph ⟨_, hV⟩ = Φ' (K.triangulation.toHomeomorph ⟨_, hy⟩) :=
            (congrArg V.toHomeomorph (Subtype.ext (congrArg
              (fun w : stdSimplex ℝ (Fin V.numVertices) => w.1) hyx.symm))).trans (hpg y hy hV')
          obtain ⟨s, hs, -⟩ := (hmeet _ _).1
            ((htgtA (U'.triangulation.toHomeomorph ⟨_, hx⟩) fun s _ => hno' s).trans
              (hp.symm.trans he₂))
          exact hno' s (hκ hs).symm
        obtain ⟨s, hs⟩ := hq
        obtain ⟨z, hz, -, hzx⟩ := exists_map_eq_of_eq _ _ he'.injective he'U he'p hx hs
        exact ⟨carrier z, (mem_stdRealization_iff _ _).1 hz,
          by rw [← carrier_map he'.injective, hzx, hxt]⟩
      singleton_mem_left := U'.triangulation.singleton_mem
      singleton_mem_right := K.triangulation.singleton_mem
      singleton_mem := hMv }
  have hbig : IsPushout U.triangulation.complex.toPreAbstractSimplicialComplex
      Z.triangulation.complex.toPreAbstractSimplicialComplex M
      V.complex.toPreAbstractSimplicialComplex Z.relative.target q f pM :=
    { strictMono_left := Z.relative.target_strictMono
      strictMono_right := hleft.strictMono_inl
      strictMono_inl := hpush.strictMono_inl
      strictMono_inr := hpM
      image_left_mem := fun u hu => Z.relative.image_target_mem u hu
      image_right_mem := fun u hu => Or.inl ⟨u, hu, rfl⟩
      comp_eq := fun x => (hq x).symm
      faces_iff := fun s => by
        rw [hpush.faces_iff]
        constructor
        · rintro (hs | ⟨t, ht, rfl⟩)
          · exact Or.inl hs
          · exact Or.inr ⟨t.image g', Or.inr ⟨t, ht, rfl⟩, hgi t⟩
        · rintro (hs | ⟨t, ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩, rfl⟩)
          · exact Or.inl hs
          · exact Or.inl ⟨_, Z.relative.image_target_mem u hu,
              by rw [Finset.image_image, hqi]⟩
          · exact Or.inr ⟨u, hu, (hgi u).symm⟩
      common := fun t ht t' ht' heq => by
        rcases ht' with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · rw [hqi, ← Finset.image_image] at heq
          exact ⟨u, hu, (Finset.image_injective hpush.strictMono_inl.injective heq).symm⟩
        · rw [hgi] at heq
          obtain ⟨w, hw, hwt⟩ := hpush.common t ht u hu heq
          exact ⟨w.image e, heU w hw, by rw [Finset.image_image, hwt]⟩
      singleton_mem_left := Z.triangulation.singleton_mem
      singleton_mem_right := hMv
      singleton_mem := V.singleton_mem }
  -- the relative complex
  have hsimg : ∀ s ∈ U.triangulation.faces, s.image (f ∘ Z.relative.source) ∈ V.faces :=
    fun s hs => by
      rw [← Finset.image_image]
      exact hA' _ (Z.relative.image_source_mem s hs)
  obtain ⟨R₁, hR₁, hR₁'⟩ := exists_relativeComplex_of_points (TwoBordism.cylinder A) (T := U)
    (T' := U') V hV (f ∘ Z.relative.source) k hsm hk hsimg hkfaces hs₀
    (fun x hx hy => (hpk x hx).choose_spec.trans (by rw [zero_eq_halfLineMk]))
  let K₁ : CobordismTriangulation (TwoBordism.cylinder A) U U' := ⟨V, R₁,
    fun x hx hy => by
      refine Eq.trans ?_ (hs₀ x hx (hR₁ ▸ hy))
      exact congrArg V.toHomeomorph (Subtype.ext (by simp only [hR₁])),
    fun x hx hy => by
      refine Eq.trans ?_ ((hpk x hx).choose_spec.trans (by rw [zero_eq_halfLineMk]))
      exact congrArg V.toHomeomorph (Subtype.ext (by simp only [hR₁']))⟩
  have hrep : IsReplacement K.relative U.closure U'.closure M e e' q q' g' :=
    { source_pushout := hleft
      target_pushout := hright
      disc_sides := fun i => by
        refine List.map_injective_iff.2 (hpM.injective.prodMap hpM.injective) ?_
        have h₁ := congrArg (List.map (Prod.map f f)) (Z.relative.disc_sides i)
        have h₂ := R₁.disc_sides i
        simp only [List.map_map, hR₁, hR₁'] at h₁ h₂ ⊢
        refine Eq.trans ?_ (h₁.symm.trans (h₂.trans ?_))
        · exact List.map_congr_left fun d _ => Prod.ext (hq _) (hq _)
        · exact List.map_congr_left fun d _ => Prod.ext (hq' _).symm (hq' _).symm }
  -- the positive orderings
  have hord := isTriangleOrder_of_isSmoothlyOrientable U.smooth
  have hord' := isTriangleOrder_of_isSmoothlyOrientable U'.smooth
  have hmapl : ∀ {X : SurfaceTriangulation reversed S p} {Y : SurfaceTriangulation reversed A p'}
      {d : Fin X.triangulation.numVertices → Fin Y.triangulation.numVertices},
      StrictMono d → (∀ s ∈ X.triangulation.faces, s.image d ∈ Y.triangulation.faces) →
      (∀ (x : stdSimplex ℝ (Fin X.triangulation.numVertices))
        (hx : (x : Fin X.triangulation.numVertices → ℝ) ∈ X.triangulation.complex.stdRealization)
        (hy : (stdSimplex.map d x : Fin Y.triangulation.numVertices → ℝ) ∈
          Y.triangulation.complex.stdRealization),
        Y.triangulation.toHomeomorph ⟨_, hy⟩ = a (X.triangulation.toHomeomorph ⟨_, hx⟩)) →
      ∀ u v w, X.triangulation.IsPositiveOrdering (orientBy reversed S.orientation) ![u, v, w] →
        Y.triangulation.IsPositiveOrdering (orientBy reversed A.orientation) ![d u, d v, d w] :=
    fun {X} {Y} {d} hd hdU hdp u v w hσ => by
      have := isPositiveOrderingOver_of_lift (o := orientBy reversed A.orientation) (π := id)
        (π₁ := id) hd.injective
        hdU (Φ := a) (φ := a) (fun x hx hy => hdp x hx hy) (fun _ => rfl)
        (fun x hx => ⟨(hloc x hx).1.mdifferentiableAt (by simp),
          preservesAt_orientBy_both reversed (hloc x hx).2⟩) hσ
      rwa [show d ∘ ![u, v, w] = ![d u, d v, d w] from
        funext fun i => by fin_cases i <;> rfl] at this
  have htransfer : ∀ (σ : Fin 3 → Fin U.triangulation.numVertices)
      (σ' : Fin 3 → Fin U'.triangulation.numVertices),
      k ∘ σ' = (f ∘ Z.relative.target) ∘ σ →
      (∀ u ∈ T.triangulation.faces, u.image e ≠ Finset.univ.image σ) →
      U.triangulation.IsPositiveOrdering (orientBy reversed A.orientation) σ →
        U'.triangulation.IsPositiveOrdering (orientBy reversed A.orientation) σ' := by
    intro σ σ' hσσ hout hσ
    have hσi : Injective σ := hσ.1
    have hmem : Finset.univ.image σ' ∈ U'.triangulation.faces := by
      obtain ⟨r, hr, -, hrk⟩ := hkeep _ hσ.2.1 hout
      rw [Finset.image_image (f := σ), ← hσσ, ← Finset.image_image (f := σ')] at hrk
      exact Finset.image_injective hk.injective hrk ▸ hFU' r hr
    refine isPositiveOrdering_transfer (α := id) (β := id)
      (oL := orientBy reversed A.orientation) injective_id
      (Injective.of_comp (f := k) (hσσ ▸ hfU.injective.comp hσi)) hmem (fun t hy hy' => ?_) hσ
    have hct : carrier (stdSimplex.map σ (TriangulationB.barycentric t)) =
        Finset.univ.image σ := by
      rw [carrier_map hσi]
      refine congrArg _ (Finset.eq_univ_of_forall fun i => mem_carrier.2 ?_)
      exact (ShortProofs.TVClosedValues.barycentric_pos t i).ne'
    have hoff : ∀ s, a s ≠ U.triangulation.toHomeomorph ⟨_, hy⟩ := fun s hs => by
      obtain ⟨z, hz, -, hzx⟩ := exists_map_eq_of_eq _ _ he.injective heU hep hy hs
      exact hout _ ((mem_stdRealization_iff _ _).1 hz)
        (by rw [← carrier_map he.injective, hzx, hct])
    obtain ⟨hy₁, hp₁⟩ := hU₁ _ hy
    obtain ⟨hy₂, hp₂⟩ := hpk _ hy'
    rw [htgtA _ fun s _ => hoff s] at hp₁
    refine ⟨_, rfl, hκ (hp₁.symm.trans (Eq.trans ?_ hp₂)),
      ⟨(Diffeomorph.refl _ _ _).isLocalDiffeomorph _, Manifold.Orientation.preservesAt_id _ _⟩,
      (Diffeomorph.refl _ _ _).isLocalDiffeomorph _, Manifold.Orientation.preservesAt_id _ _⟩
    refine congrArg V.toHomeomorph (Subtype.ext ?_)
    exact congrArg (fun w : stdSimplex ℝ (Fin V.numVertices) => w.1)
      (((stdSimplex.map_comp_apply _ _ _).trans (by rw [← hσσ])).trans
        (stdSimplex.map_comp_apply _ _ _).symm)
  refine ⟨Z, K₁, sM.card, M, q, q', g', hrep, f, pM,
    { replacement := hrep
      pushout := hbig
      source_eq := fun x => congrFun hR₁ x
      target_eq := fun x => (congrFun hR₁' x).trans (hq' x).symm
      orientation_left := fun σ => hZK σ.toFun σ.toFun_injective
        (σ.image_toFun ▸ σ.verts_mem)
      orientation_right := fun σ => by
        rw [show pM ∘ g' = g from funext hg]
        exact hKK σ.toFun σ.toFun_injective (σ.image_toFun ▸ σ.verts_mem) },
    fun x => hpM.injective ((hq _).trans ((hq' _).trans (hkI x)).symm),
    { left := hleft
      right := hright
      order_left := hord
      order_right := hord'
      part_left := Surfaces.isCoherent_of_discClosure
        (isTriangleOrder_of_isSmoothlyOrientable T.smooth) T.closure
      part_right := Surfaces.isCoherent_of_discClosure
        (isTriangleOrder_of_isSmoothlyOrientable T'.smooth) T'.closure
      map_left := hmapl he heU hep
      map_right := hmapl he' he'U he'p
      outside := fun a b c a' b' c' ha hb hc hf hout => by
        have hk₁ : ∀ {x y}, q x = q' y → k y = f (Z.relative.target x) := fun {x y} hxy => by
          rw [← hq', ← hxy, hq]
        refine ⟨fun hp => htransfer ![a, b, c] ![a', b', c'] (funext fun i => ?_)
          (by rw [image_vecThree]; exact hout) hp, fun hp => ?_⟩
        · fin_cases i
          exacts [hk₁ ha, hk₁ hb, hk₁ hc]
        obtain ⟨hab, hac, hbc, -⟩ := hord'.triangle _ _ _ hp
        refine (hord.positive a b c (fun hh => hab (hk.injective (by rw [hk₁ ha, hk₁ hb, hh])))
          (fun hh => hac (hk.injective (by rw [hk₁ ha, hk₁ hc, hh])))
          (fun hh => hbc (hk.injective (by rw [hk₁ hb, hk₁ hc, hh]))) hf).resolve_right
          fun hp' => hord'.asymm _ _ _ hp (htransfer ![a, c, b] ![a', c', b']
            (funext fun i => ?_) (by rw [image_vecThree, Finset.pair_comm c b]; exact hout) hp')
        fin_cases i
        exacts [hk₁ ha, hk₁ hc, hk₁ hb]
      rim_left := (exists_free_of_free K).1
      rim_right := (exists_free_of_free K).2
      seam := fun s hs s' hs' heq => exists_free_of_common K hs hs' heq }⟩

end ShortProofs.TuraevViroExtended
