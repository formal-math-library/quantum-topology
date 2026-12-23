/-
Bordisms with positive boundary and connected surfaces of every genus.
-/
import Canon.Lemmas.StableMappingClass.Classifying.Proofs.Parametrisations
import Canon.Lemmas.StableMappingClass.Classifying.StructureGraphs
import Canon.Lemmas.StableMappingClass.HomSpaces.GermExtension
import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.CollaredSurface
import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.EndGerm
import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.SlabStructure

/-!
# Bordisms with a connected surface of any genus

Between a vertex and a later one with nonempty slice there are bordisms with positive boundary
whose surface is connected of any given genus: a surface bounding the curves at the two levels is
put into the slab, starting as the family of the two ends, and the structure of complex lines of
the ends extends over it.

## Main results

* `StableMappingClass.HomSpaces.exists_positiveBordism`
-/

open Bundle Set Filter Topology Function Module HigherBord CobordismProgram
open CobordismProgram.TangentialFibre (vec)
open StableMappingClass.PositiveBoundary (slice mem_slice_iff IsPositiveBordism)
open StableMappingClass.Classifying (IsSlabEmbedding IsSmoothFamily SlabBase slabCarrier slabPoint
  isFamily_slabCarrier eq_of_vec_eq padTo toInfinity toInfinity_padTo
  continuous_toInfinity ReferenceEmbedding Marking)
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.HomSpaces

variable {r n : ℕ} {M : Set (Total r 1 0)} {M' : Set (Total n 1 0)}
  {f : verticalBundle M → TotalSpace ComplexModel ComplexFibre}
  {f' : verticalBundle M' → TotalSpace ComplexModel ComplexFibre}

/-- The line of one bundle map at a point is in that of another when its vectors are. -/
theorem proj_le_of_forall_vec_eq (hf : IsBundleMap ComplexModel M f)
    (hf' : IsBundleMap ComplexModel M' f') {q : verticalBundle M} {q' : verticalBundle M'}
    (h : ∀ q₁' : verticalBundle M', q₁'.1.1 = q'.1.1 →
      ∃ q₁ : verticalBundle M, q₁.1.1 = q.1.1 ∧ vec (f q₁).snd = vec (f' q₁').snd) :
    (f' q').proj.1.1 ≤ (f q).proj.1.1 := by
  obtain ⟨b', L', hL'⟩ := hf'.2 ⟨q'.1.1, q'.2.1⟩
  obtain ⟨b, L, hL⟩ := hf.2 ⟨q.1.1, q.2.1⟩
  have e' : (f' q').proj = b' := congrArg TotalSpace.proj (hL' ⟨q'.1.2, q'.2.2⟩)
  have e : (f q).proj = b := congrArg TotalSpace.proj (hL ⟨q.1.2, q.2.2⟩)
  rw [e, e']
  intro w hw
  obtain ⟨v, hv⟩ := L'.surjective (⟨w, hw⟩ : ComplexFibre b')
  obtain ⟨⟨⟨y, u⟩, hy, hu⟩, hqy, hvec⟩ := h ⟨(q'.1.1, v.1), q'.2.1, v.2⟩ rfl
  obtain rfl : y = q.1.1 := hqy
  have h1 : vec (f ⟨(q.1.1, u), hy, hu⟩).snd = vec (L ⟨u, hu⟩) :=
    congrArg (fun p : TotalSpace ComplexModel ComplexFibre => vec p.snd) (hL ⟨u, hu⟩)
  have h2 : vec (f' ⟨(q'.1.1, v.1), q'.2.1, v.2⟩).snd = w :=
    (congrArg (fun p : TotalSpace ComplexModel ComplexFibre => vec p.snd) (hL' v)).trans
      (congrArg (fun p : ComplexFibre b' => vec p) hv)
  exact (congrArg (· ∈ b.1.1) ((h1.symm.trans hvec).trans h2)).mp
    (TangentialFibre.vec_mem (L ⟨u, hu⟩))

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] [T2Space S] {a b : ℝ}
  {g : S → ExtSimplex 0 → (Fin n → ℝ) × ℝ}

omit [T2Space S] in
/-- Where a slab embedding with a structure is a family with a bundle map, the graphs agree. -/
theorem mem_bundleGraph_iff_of_agree (hf : IsBundleMap ComplexModel M f)
    (hdim : ∀ x : M, finrank ℝ (verticalSpace M x.1) = 2) (hg : IsSlabEmbedding a b g)
    {f' : verticalBundle (slabCarrier g) → TotalSpace ComplexModel ComplexFibre}
    (hf' : IsBundleMap ComplexModel (slabCarrier g) f')
    {L : ∀ z, hg.field.plane z →ₗ[ℝ] (ℕ →₀ ℝ)}
    (hvec : ∀ x : hg.field.Point,
      vec (f' (hg.bundleHomeomorph x)).snd = L x.1.1 (hg.field.vector x))
    (hrn : r ≤ n) {y : (Fin r → ℝ) × (Fin 1 → ℝ)} {z₀ : SlabBase S 0}
    (hy : (y.1, y.2, ExtSimplex.vertex 0) ∈ M)
    (hpt : (slabPoint g (z₀.1.1, z₀.2)).toInf =
      Total.toInf ((y.1, y.2, ExtSimplex.vertex 0) : Total r 1 0))
    (h : ∀ x : hg.field.Point, x.1.1 = z₀ → ∃ q : verticalBundle M,
      q.1.1 = (y.1, y.2, ExtSimplex.vertex 0) ∧
        (fun i : Fin n => extendZero r q.1.2.1 i, q.1.2.2) = x.1.2 ∧
        L x.1.1 (hg.field.vector x) = vec (f q).snd)
    {w : GraphInf ComplexModel ComplexFibre 1 0}
    (hw : w.1.1 = Total.toInf ((y.1, y.2, ExtSimplex.vertex 0) : Total r 1 0)) :
    w ∈ bundleGraph f' ↔ w ∈ bundleGraph f := by
  have hinj : ∀ {k : ℕ} (u u' : Total k 1 0), u.toInf = u'.toInf → u = u' := fun {k} u u' e =>
    Prod.ext (extendZero_injective k (congrArg Prod.fst e))
      (congrArg Prod.snd e :)
  let pr : ((Fin n → ℝ) × (Fin 1 → ℝ)) →ₗ[ℝ] (Fin r → ℝ) × (Fin 1 → ℝ) :=
    (LinearMap.funLeft ℝ ℝ (Fin.castLE hrn)).prodMap LinearMap.id
  have hq : ∀ v : hg.field.plane z₀, ∃ hv : pr v ∈ verticalSpace M (y.1, y.2, ExtSimplex.vertex 0),
      (fun i : Fin n => extendZero r (pr v).1 i, (pr v).2) = (v : (Fin n → ℝ) × (Fin 1 → ℝ)) ∧
        vec (f ⟨(_, pr v), hy, hv⟩).snd =
          vec (f' (hg.bundleHomeomorph (hg.field.point z₀ v))).snd := fun v => by
    obtain ⟨⟨⟨y', u⟩, hy', hu⟩, e1, e2, e3⟩ := h (hg.field.point z₀ v) rfl
    obtain rfl : y' = _ := e1
    have e : pr v = u := by
      rw [show (v : (Fin n → ℝ) × (Fin 1 → ℝ)) = _ from e2.symm]
      exact Prod.ext (funext fun i => by simp [pr, extendZero, LinearMap.funLeft_apply, i.isLt]) rfl
    subst e
    exact ⟨hu, e2, (e3.symm.trans (hvec _).symm)⟩
  let Φ : hg.field.plane z₀ →ₗ[ℝ] verticalSpace M (y.1, y.2, ExtSimplex.vertex 0) :=
    (pr ∘ₗ (hg.field.plane z₀).subtype).codRestrict _ fun v => (hq v).1
  have hΦi : Injective Φ := (injective_iff_map_eq_zero Φ).2 fun v hv => by
    have h0 : pr v = 0 := congrArg Subtype.val hv
    obtain ⟨-, e, -⟩ := hq v
    rw [h0] at e
    exact Subtype.ext (e.symm.trans (Prod.ext (funext fun i => by simp [extendZero]) rfl))
  have : FiniteDimensional ℝ (verticalSpace M (y.1, y.2, ExtSimplex.vertex 0)) :=
    FiniteDimensional.of_finrank_pos (by rw [hdim ⟨_, hy⟩]; norm_num)
  have hΦ : Surjective Φ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((Classifying.PlaneField.finrank_plane z₀).trans (hdim ⟨_, hy⟩).symm)).1 hΦi
  have hsurj : ∀ q₀ : verticalBundle M, q₀.1.1 = (y.1, y.2, ExtSimplex.vertex 0) →
      ∃ v : hg.field.plane z₀, (⟨(_, pr v), hy, (hq v).1⟩ : verticalBundle M) = q₀ := by
    rintro ⟨⟨y', u⟩, hy', hu⟩ e
    obtain rfl : y' = _ := e
    obtain ⟨v, hv⟩ := hΦ ⟨u, hu⟩
    exact ⟨v, Subtype.ext (Prod.ext rfl (congrArg Subtype.val hv :))⟩
  have hover : ∀ q' : verticalBundle (slabCarrier g),
      q'.1.1 = slabPoint g (z₀.1.1, z₀.2) → ∃ v,
          hg.bundleHomeomorph (hg.field.point z₀ v) = q' := by
    rintro ⟨⟨y', u⟩, hy', hu⟩ e
    obtain rfl : y' = _ := e
    exact ⟨⟨u, (SetLike.ext_iff.1 (hg.verticalSpace_slabPoint z₀) u).1 hu⟩, rfl⟩
  have htriple : ∀ v : hg.field.plane z₀,
      ((((hg.bundleHomeomorph (hg.field.point z₀ v)).1.1.toInf,
        (extendZero n (v : (Fin n → ℝ) × (Fin 1 → ℝ)).1, (v : (Fin n → ℝ) × (Fin 1 → ℝ)).2)),
        f' (hg.bundleHomeomorph (hg.field.point z₀ v))) : GraphInf ComplexModel ComplexFibre 1 0) =
      ((Total.toInf ((y.1, y.2, ExtSimplex.vertex 0) : Total r 1 0),
        (extendZero r (pr v).1, (pr v).2)), f ⟨(_, pr v), hy, (hq v).1⟩) := fun v => by
    obtain ⟨-, e2, e3⟩ := hq v
    refine Prod.ext (Prod.ext hpt ?_) (eq_of_vec_eq (le_antisymm ?_ ?_) e3.symm)
    · refine (congrArg (fun u : (Fin n → ℝ) × (Fin 1 → ℝ) => (extendZero n u.1, u.2))
        e2.symm).trans ?_
      exact Prod.ext (show extendZero n (fun i : Fin n => extendZero r (pr v).1 i) =
        extendZero r (pr v).1 from congrArg Prod.fst (toInfinity_padTo hrn ((pr v).1, (0 : ℝ)))) rfl
    · refine proj_le_of_forall_vec_eq hf hf' fun q₁' hq₁' => ?_
      obtain ⟨v₁, rfl⟩ := hover q₁' hq₁'
      exact ⟨⟨(_, pr v₁), hy, (hq v₁).1⟩, rfl, (hq v₁).2.2⟩
    · refine proj_le_of_forall_vec_eq hf' hf fun q₁ hq₁ => ?_
      obtain ⟨v₁, rfl⟩ := hsurj q₁ hq₁
      exact ⟨hg.bundleHomeomorph (hg.field.point z₀ v₁), rfl, (hq v₁).2.2.symm⟩
  constructor
  · rintro ⟨q', rfl⟩
    obtain ⟨v, rfl⟩ := hover q' (hinj _ _ (hw.trans hpt.symm))
    exact ⟨⟨(_, pr v), hy, (hq v).1⟩, (htriple v).symm⟩
  · rintro ⟨q₀, rfl⟩
    obtain ⟨v, rfl⟩ := hsurj q₀ (hinj _ _ hw)
    exact ⟨hg.bundleHomeomorph (hg.field.point z₀ v), htriple v⟩

/-- At the point of a vector the family is there at the only parameter. -/
theorem mem_point_vertex (q : verticalBundle M) :
    (q.1.1.1, q.1.1.2.1, ExtSimplex.vertex 0) ∈ M := by
  rw [← ExtSimplex.eq_vertex_zero q.1.1.2.2]
  exact q.2.1

omit [T2Space S] in
/-- Near the two levels the graph over a slab embedding that starts as a family with a bundle map
is the graph of the family. -/
theorem mem_bundleGraph_iff_near (hf : IsBundleMap ComplexModel M f)
    {F : S → (Fin n → ℝ) × ℝ}
    (hg : IsSlabEmbedding a b fun x (_ : ExtSimplex 0) => F x)
    {f' : verticalBundle (slabCarrier fun x (_ : ExtSimplex 0) => F x) →
      TotalSpace ComplexModel ComplexFibre}
    (hf' : IsBundleMap ComplexModel (slabCarrier fun x (_ : ExtSimplex 0) => F x) f')
    {L : ∀ z, hg.field.plane z →ₗ[ℝ] (ℕ →₀ ℝ)}
    (hvec : ∀ x : hg.field.Point,
      vec (f' (hg.bundleHomeomorph x)).snd = L x.1.1 (hg.field.vector x))
    (hrn : r ≤ n) {U : Set S} {Γ : S → (Fin r → ℝ) × (Fin 1 → ℝ)}
    (hFΓ : ∀ x ∈ U, ∀ _ : ExtSimplex 0, F x = padTo r n ((Γ x).1, (Γ x).2 0))
    (hΓM : ∀ x ∈ U, ((Γ x).1, (Γ x).2, ExtSimplex.vertex 0) ∈ M)
    (hLΓ : ∀ x : hg.field.Point, x.1.1.1.1 ∈ U → ∃ q : verticalBundle M,
      q.1.1 = ((Γ x.1.1.1.1).1, (Γ x.1.1.1.1).2, ExtSimplex.vertex 0) ∧
        (fun i : Fin n => extendZero r q.1.2.1 i, q.1.2.2) = x.1.2 ∧
        L x.1.1 (hg.field.vector x) = vec (f q).snd)
    (hΓb : ∀ x ∈ (𝓡∂ 2).boundary S, (Γ x).2 0 = a ∨ (Γ x).2 0 = b) {ε : ℝ}
    (hεU : ∀ x ∉ U, ε ≤ (F x).2 - a ∧ ε ≤ b - (F x).2)
    (hsurj : ∀ y : (Fin r → ℝ) × (Fin 1 → ℝ), (y.1, y.2, ExtSimplex.vertex 0) ∈ M →
      y.2 0 ∈ Icc a b → (y.2 0 < a + ε ∨ b - ε < y.2 0) → ∃ x ∈ U, Γ x = y)
    {w : GraphInf ComplexModel ComplexFibre 1 0} (hwI : graphTime w ∈ Ioo a b)
    (hw : graphTime w < a + ε ∨ b - ε < graphTime w) :
    w ∈ bundleGraph f' ↔ w ∈ bundleGraph f := by
  have hptU : ∀ x ∈ U, ∀ s : ExtSimplex 0,
      (slabPoint (fun x (_ : ExtSimplex 0) => F x) (x, s)).toInf =
      Total.toInf (((Γ x).1, (Γ x).2, ExtSimplex.vertex 0) : Total r 1 0) := fun x hx s => by
    have e := hFΓ x hx s
    refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (ExtSimplex.eq_vertex_zero s))
    · show extendZero n (F x).1 = extendZero r (Γ x).1
      rw [e]
      exact congrArg Prod.fst (toInfinity_padTo hrn ((Γ x).1, (Γ x).2 0))
    · show (F x).2 = (Γ x).2 i
      rw [e, Subsingleton.elim i 0]
      rfl
  have core : ∀ (x : S) (hx : x ∉ (𝓡∂ 2).boundary S), x ∈ U →
      w.1.1 = Total.toInf (((Γ x).1, (Γ x).2, ExtSimplex.vertex 0) : Total r 1 0) →
      (w ∈ bundleGraph f' ↔ w ∈ bundleGraph f) := fun x hx hxU hxw =>
    mem_bundleGraph_iff_of_agree hf (finrank_verticalSpace hf) hg hf' hvec hrn
      (z₀ := (⟨x, hx⟩, ExtSimplex.vertex 0)) (hΓM x hxU)
      (hptU x hxU _) (fun u hu => by
        obtain ⟨⟨z, v⟩, hv⟩ := u
        obtain rfl : z = _ := hu
        exact hLΓ ⟨_, hv⟩ hxU) hxw
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨q, hq⟩ := id h
    obtain ⟨⟨x, s⟩, hx, hxq⟩ := q.2.1
    have ht : graphTime w = (F x).2 := by
      rw [← hq]
      exact (congrArg (fun y : Total n 1 0 => y.2.1 0) hxq).symm
    have hxU : x ∈ U := by_contra fun hxU => by
      have h1 := (hεU x hxU).1
      have h2 := (hεU x hxU).2
      rcases hw with h3 | h3 <;> linarith
    refine (core x hx hxU ?_).1 h
    rw [← hq, ← hptU x hxU s]
    exact congrArg Total.toInf hxq.symm
  · obtain ⟨q, hq⟩ := id h
    have ht : graphTime w = q.1.1.2.1 0 := by rw [← hq]; rfl
    obtain ⟨x, hxU, hxy⟩ := hsurj (q.1.1.1, q.1.1.2.1) (mem_point_vertex q)
      (show q.1.1.2.1 0 ∈ Icc a b by rw [← ht]; exact Ioo_subset_Icc_self hwI)
          (show q.1.1.2.1 0 < a + ε ∨ b - ε < q.1.1.2.1 0 by rw [← ht]; exact hw)
    have hxi : x ∉ (𝓡∂ 2).boundary S := fun hxb => by
      have e : (Γ x).2 0 = graphTime w := by rw [hxy, ht]
      rcases hΓb x hxb with h' | h' <;> rw [e] at h' <;> linarith [hwI.1, hwI.2]
    refine (core x hxi hxU ?_).2 h
    rw [← hq, hxy]
    exact congrArg Total.toInf (Prod.ext rfl (Prod.ext rfl (ExtSimplex.eq_vertex_zero _)) :
      q.1.1 = ((q.1.1.1, q.1.1.2.1, ExtSimplex.vertex 0) : Total r 1 0))

/-- A graph in a slab with the slices of the two ends at its levels. -/
def endGlue (A B : CobObj ComplexModel ComplexFibre 2 0) (a b : ℝ)
    (G : Set (GraphInf ComplexModel ComplexFibre 1 0)) :
    Set (GraphInf ComplexModel ComplexFibre 1 0) :=
  G ∪ (A.cylinder ∩ {w | graphTime w = a}) ∪ (B.cylinder ∩ {w | graphTime w = b})

variable {A B : CobObj ComplexModel ComplexFibre 2 0}
  {G : Set (GraphInf ComplexModel ComplexFibre 1 0)}

/-- The glued graph has its times in the closed interval. -/
theorem time_mem_Icc_endGlue (hAB : a < b) (hslab : ∀ w ∈ G, graphTime w ∈ Ioo a b)
    {w : GraphInf ComplexModel ComplexFibre 1 0} (hw : w ∈ endGlue A B a b G) :
    graphTime w ∈ Icc a b := by
  rcases hw with (h | ⟨-, h⟩) | ⟨-, h⟩
  · exact Ioo_subset_Icc_self (hslab w h)
  · rw [show graphTime w = a from h]
    exact left_mem_Icc.2 hAB.le
  · rw [show graphTime w = b from h]
    exact right_mem_Icc.2 hAB.le

/-- Inside the slab the glued graph is the graph there. -/
theorem mem_endGlue_iff {w : GraphInf ComplexModel ComplexFibre 1 0}
    (hw : graphTime w ∈ Ioo a b) : w ∈ endGlue A B a b G ↔ w ∈ G := by
  refine ⟨?_, fun h => Or.inl (Or.inl h)⟩
  rintro ((h | ⟨-, h⟩) | ⟨-, h⟩)
  · exact h
  · exact absurd (show graphTime w = a from h) hw.1.ne'
  · exact absurd (show graphTime w = b from h) hw.2.ne

omit [T2Space S] in
/-- A slab embedding with a bundle map that agrees with the ends near the two levels gives a
bordism between them. -/
theorem exists_bordism_endGlue (hAB : a < b) (hAt : ∀ s, A.time s = a) (hBt : ∀ s, B.time s = b)
    (hg : IsSlabEmbedding a b g)
    {f' : verticalBundle (slabCarrier g) → TotalSpace ComplexModel ComplexFibre}
    (hf' : IsBundleMap ComplexModel (slabCarrier g) f') {ε : ℝ} (hε : 0 < ε) (hεb : a + ε ≤ b)
    (hleft : ∀ w, graphTime w ∈ Ioo a b → graphTime w < a + ε →
      (w ∈ bundleGraph f' ↔ w ∈ A.cylinder))
    (hright : ∀ w, graphTime w ∈ Ioo a b → b - ε < graphTime w →
      (w ∈ bundleGraph f' ↔ w ∈ B.cylinder)) :
    ∃ W : Bordism A B, W.graph = endGlue A B a b (bundleGraph f') := by
  have hslab : ∀ w ∈ bundleGraph f', graphTime w ∈ Ioo a b := by
    rintro _ ⟨q, rfl⟩
    exact (isFamily_slabCarrier hg).mem_domain _ q.2.1
  exact ⟨
    { graph := endGlue A B a b (bundleGraph f')
      time_lt := fun s => by rw [hAt, hBt]; exact hAB
      time_le_graphTime := fun w hw => (hAt _).symm ▸ (time_mem_Icc_endGlue hAB hslab hw).1
      graphTime_le_time := fun w hw => (hBt _).symm ▸ (time_mem_Icc_endGlue hAB hslab hw).2
      collar_left := ⟨fun _ => ε, continuous_const, fun _ => hε, fun w h1 h2 => by
        rw [hAt] at h1 h2
        rcases h1.eq_or_lt with h | h
        · refine ⟨?_, fun hc => Or.inl (Or.inr ⟨hc, h.symm⟩)⟩
          rintro ((hc | ⟨hc, -⟩) | ⟨-, hc⟩)
          · exact absurd h (hslab w hc).1.ne
          · exact hc
          · exact absurd (h.trans hc) hAB.ne
        · have hI : graphTime w ∈ Ioo a b := ⟨h, by linarith⟩
          exact (mem_endGlue_iff hI).trans (hleft w hI h2)⟩
      collar_right := ⟨fun _ => ε, continuous_const, fun _ => hε, fun w h1 h2 => by
        rw [hBt] at h1 h2
        rcases h1.eq_or_lt with h | h
        · refine ⟨?_, fun hc => Or.inr ⟨hc, h⟩⟩
          rintro ((hc | ⟨-, hc⟩) | ⟨hc, -⟩)
          · exact absurd h (hslab w hc).2.ne
          · exact absurd ((show graphTime w = a from hc).symm.trans h) hAB.ne
          · exact hc
        · have hI : graphTime w ∈ Ioo a b := ⟨by linarith, h⟩
          exact (mem_endGlue_iff hI).trans (hright w hI h2)⟩
      isFamily := by
        have hs : timeSlab A.time B.time =
            timeSlab (fun _ : ExtSimplex 0 => a) fun _ => b := by
          rw [show A.time = fun _ => a from funext hAt, show B.time = fun _ => b from funext hBt]
        rw [hs]
        exact .of_isFamily (isFamily_slabCarrier hg) hf' (Set.ext fun w =>
          ⟨fun h => ⟨Or.inl (Or.inl h), hslab w h⟩, fun h => (mem_endGlue_iff h.2).1 h.1⟩) }, rfl⟩

omit [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] [T2Space S] in
/-- The slices of the glued graph are the image of the embedding. -/
theorem slice_endGlue_slab {m : ℝ} (ham : a < m) (hmb : m < b)
    (hEA : ∀ w, graphTime w < m → (w ∈ bundleGraph f ↔ w ∈ A.cylinder))
    (hEB : ∀ w, m < graphTime w → (w ∈ bundleGraph f ↔ w ∈ B.cylinder))
    {F : S → (Fin n → ℝ) × ℝ}
    (f' : verticalBundle (slabCarrier fun x (_ : ExtSimplex 0) => F x) →
      TotalSpace ComplexModel ComplexFibre)
    (hrn : r ≤ n) {U : Set S} (hbU : (𝓡∂ 2).boundary S ⊆ U)
    {Γ : S → (Fin r → ℝ) × (Fin 1 → ℝ)}
    (hFΓ : ∀ x ∈ U, ∀ _ : ExtSimplex 0, F x = padTo r n ((Γ x).1, (Γ x).2 0))
    (hΓM : ∀ x ∈ (𝓡∂ 2).boundary S, ((Γ x).1, (Γ x).2, ExtSimplex.vertex 0) ∈ M)
    (hΓb : ∀ x ∈ (𝓡∂ 2).boundary S, (Γ x).2 0 = a ∨ (Γ x).2 0 = b)
    (hsurj : ∀ y : (Fin r → ℝ) × (Fin 1 → ℝ), (y.1, y.2, ExtSimplex.vertex 0) ∈ M →
      (y.2 0 = a ∨ y.2 0 = b) → ∃ x ∈ U, Γ x = y) (s : ExtSimplex 0) :
    slice (endGlue A B a b (bundleGraph f')) s = range fun x => toInfinity (F x) := by
  ext p
  rw [mem_slice_iff]
  constructor
  · rintro ⟨w, hw, h1, h2, -⟩
    have hedge : w ∈ bundleGraph f → (graphTime w = a ∨ graphTime w = b) →
        p ∈ range fun x => toInfinity (F x) := fun h ht => by
      obtain ⟨q, rfl⟩ := h
      obtain ⟨x, hxU, hxy⟩ := hsurj (q.1.1.1, q.1.1.2.1) (mem_point_vertex q) ht
      refine ⟨x, ?_⟩
      show toInfinity (F x) = p
      rw [hFΓ x hxU s, toInfinity_padTo hrn, hxy]
      exact Prod.ext h1 h2
    rcases hw with (h | ⟨h, ht⟩) | ⟨h, ht⟩
    · obtain ⟨q, rfl⟩ := h
      obtain ⟨⟨x, s'⟩, -, hxq⟩ := q.2.1
      refine ⟨x, Prod.ext ?_ ?_⟩
      · exact (congrArg (fun y : Total n 1 0 => extendZero n y.1) hxq).trans h1
      · exact (congrArg (fun y : Total n 1 0 => y.2.1 0) hxq).trans h2
    · exact hedge ((hEA w ((show graphTime w = a from ht).trans_lt ham)).2 h) (Or.inl ht)
    · exact hedge ((hEB w (hmb.trans_eq (show graphTime w = b from ht).symm)).2 h) (Or.inr ht)
  · rintro ⟨x, rfl⟩
    by_cases hx : x ∈ (𝓡∂ 2).boundary S
    · let q : verticalBundle M := ⟨(((Γ x).1, (Γ x).2, ExtSimplex.vertex 0), 0),
        hΓM x hx, Submodule.zero_mem _⟩
      let w : GraphInf ComplexModel ComplexFibre 1 0 :=
        ((q.1.1.toInf, (extendZero r q.1.2.1, q.1.2.2)), f q)
      have e : toInfinity (F x) = (extendZero r (Γ x).1, (Γ x).2 0) := by
        rw [hFΓ x (hbU hx) s, toInfinity_padTo hrn]
        rfl
      refine ⟨w, ?_, (congrArg Prod.fst e).symm, (congrArg Prod.snd e).symm,
        (ExtSimplex.eq_vertex_zero s).symm⟩
      rcases hΓb x hx with ht | ht
      · exact Or.inl (Or.inr ⟨(hEA w (ht.trans_lt ham)).1 ⟨q, rfl⟩, ht⟩)
      · exact Or.inr ⟨(hEB w (hmb.trans_eq ht.symm)).1 ⟨q, rfl⟩, ht⟩
    · let q : verticalBundle (slabCarrier fun x (_ : ExtSimplex 0) => F x) :=
        ⟨(slabPoint (fun x (_ : ExtSimplex 0) => F x) (x, s), 0), ⟨(x, s), hx, rfl⟩,
          Submodule.zero_mem _⟩
      exact ⟨((q.1.1.toInf, (extendZero n q.1.2.1, q.1.2.2)), f' q), Or.inl (Or.inl ⟨q, rfl⟩),
        rfl, rfl, rfl⟩

/-- A bordism with connected slices that meet the later end has positive boundary. -/
theorem isPositiveBordism_of_isPreconnected_slice {A B : CobObj ComplexModel ComplexFibre 2 0}
    {W : Bordism A B} (hW : ∀ s, IsPreconnected (slice W.graph s))
    (hB : ∀ s, (slice W.graph s ∩ {p | p.2 = B.time s}).Nonempty) : IsPositiveBordism W := by
  intro s y hy hay
  have hall : slice W.graph s ∩ {p : (ℕ → ℝ) × ℝ | A.time s ≤ p.2} = slice W.graph s := by
    refine inter_eq_left.2 fun p hp => ?_
    obtain ⟨w, hw, -, h2, h3⟩ := mem_slice_iff.1 hp
    show A.time s ≤ p.2
    rw [← h2, ← h3]
    exact W.time_le_graphTime w hw
  obtain ⟨p, hp, hpb⟩ := hB s
  refine ⟨p, ?_, hpb.ge⟩
  show p ∈ connectedComponentIn (slice W.graph s ∩ _) y
  rw [hall]
  exact (hW s).subset_connectedComponentIn hy Subset.rfl hp

/-- **Bordisms with positive boundary and connected surfaces of every genus.** -/
theorem exists_positiveBordism (A B : CobObj ComplexModel ComplexFibre 2 0)
    (hAB : A.time (ExtSimplex.vertex 0) < B.time (ExtSimplex.vertex 0))
    (hB : (slice B.cylinder (ExtSimplex.vertex 0) ∩
      {p | p.2 = B.time (ExtSimplex.vertex 0)}).Nonempty) (g : ℕ) :
    ∃ W : Bordism A B, IsPositiveBordism W ∧
      ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
        (_ : IsManifold (𝓡∂ 2) ∞ S) (_ : T2Space S) (_ : CompactSpace S) (K : Marking A B S)
        (n : ℕ), K.base = W ∧ Surface.IsOfType S g n 0 := by
  set a := A.time (ExtSimplex.vertex 0)
  set b := B.time (ExtSimplex.vertex 0)
  set m := (a + b) / 2 with hm
  have ham : a < m := by rw [hm]; linarith
  have hmb : m < b := by rw [hm]; linarith
  have hAt : ∀ s, A.time s = a := fun s => congrArg A.time (ExtSimplex.eq_vertex_zero s)
  have hBt : ∀ s, B.time s = b := fun s => congrArg B.time (ExtSimplex.eq_vertex_zero s)
  obtain ⟨r, M, f, hM, hf, hG⟩ := exists_endFamily A B m
  have hEA : ∀ w : GraphInf ComplexModel ComplexFibre 1 0, graphTime w < m →
      (w ∈ bundleGraph f ↔ w ∈ A.cylinder) := fun w hw => by
    rw [hG]
    exact ⟨fun h => h.elim (fun h => h.1) fun h => absurd (show m < graphTime w from h.2) hw.not_gt,
      fun h => Or.inl ⟨h, hw⟩⟩
  have hEB : ∀ w : GraphInf ComplexModel ComplexFibre 1 0, m < graphTime w →
      (w ∈ bundleGraph f ↔ w ∈ B.cylinder) := fun w hw => by
    rw [hG]
    exact ⟨fun h => h.elim (fun h => absurd (show graphTime w < m from h.2) hw.not_gt) fun h => h.1,
      fun h => Or.inr ⟨h, hw⟩⟩
  obtain ⟨N, ι, hι, hιi, hιd, hιr, hιo⟩ := exists_endCurves hM hf hG ham hmb
  obtain ⟨p₁, hp₁, hp₁b⟩ := hB
  obtain ⟨w₁, hw₁, hw₁p, hw₁t, -⟩ := mem_slice_iff.1 hp₁
  have hw₁b : graphTime w₁ = b := hw₁t.trans hp₁b
  obtain ⟨q₁, hq₁⟩ := (hEB w₁ (hw₁b.symm ▸ hmb)).2 hw₁
  have : Nonempty N.carrier := by
    obtain ⟨x, -⟩ := (hιr ▸ ⟨mem_point_vertex q₁, Or.inr ((congrArg graphTime hq₁).trans hw₁b)⟩ :
      ((q₁.1.1.1, q₁.1.1.2.1) : (Fin r → ℝ) × (Fin 1 → ℝ)) ∈ range ι)
    exact ⟨x⟩
  obtain ⟨W, hWc, nS, hWS⟩ := exists_connected_bordism_genus N g
  obtain ⟨U₀, Γ, hU₀, hbU₀, hΓ, hΓi, hΓd, hΓt, hΓb, hΓsurj, hΓo⟩ :=
    exists_endGerm hf hG hAB rfl hι hιi hιd hιr hιo W
  -- the embedding
  have hbd : IsClosed ((𝓡∂ 2).boundary W.carrier) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (M := W.carrier) (n := ∞) (by simp)
  let Lr : ((Fin r → ℝ) × (Fin 1 → ℝ)) →L[ℝ] (Fin r → ℝ) × ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
        (ContinuousLinearMap.snd ℝ _ _))
  have hLr : Injective Lr := fun u v h => Prod.ext (Prod.ext_iff.1 h).1
    (funext fun i => by rw [Subsingleton.elim i 0]; exact (Prod.ext_iff.1 h).2)
  obtain ⟨n, F, hrn, hFs, hFi, hFd, hFG, hFt⟩ := exists_slab_embedding_eq_nhdsSet hbd hU₀ hbU₀
    (G := fun x => Lr (Γ x)) (Lr.contMDiff.comp_contMDiffOn hΓ)
    (fun x hx y hy h => hΓi hx hy (hLr h))
    (fun x hx u v h => hΓd x hx (hLr (((mfderiv_clm_comp_apply Lr
      ((hΓ.contMDiffAt (hU₀.mem_nhds hx)).mdifferentiableAt (by simp)) u).symm.trans h).trans
      (mfderiv_clm_comp_apply Lr
        ((hΓ.contMDiffAt (hU₀.mem_nhds hx)).mdifferentiableAt (by simp)) v))))
    hAB (fun x hx => (hΓt x hx).2.1) fun x hx hxb => (hΓt x hx).2.2.2 hxb
  obtain ⟨O, hO, hbO, hFO⟩ := mem_nhdsSet_iff_exists.1 hFG
  set U := U₀ ∩ O with hUdef
  have hgΓ : ∀ x ∈ U, ∀ _ : ExtSimplex 0, F x = padTo r n ((Γ x).1, (Γ x).2 0) :=
    fun x hx _ => hFO hx.2
  have hg : IsSlabEmbedding a b fun x (_ : ExtSimplex 0) => F x :=
    { smooth := IsSmoothFamily.of_map hFs
      injective := fun _ => hFi
      immersion := fun _ => hFd
      mem_Ioo := fun x hx _ => (hFt x).2 hx
      notMem_Ioo := fun x hx s h => by
        have e : (F x).2 = (Γ x).2 0 := congrArg Prod.snd (hgΓ x ⟨hbU₀ hx, hbO hx⟩ s)
        rcases hΓb x hx with h' | h' <;> rw [e, h'] at h
        · exact lt_irrefl _ h.1
        · exact lt_irrefl _ h.2 }
  obtain ⟨L, hL, U₁, hU₁, hbU₁, hU₁U, hLΓ⟩ := exists_slabStructure W.orientation hf
    (finrank_verticalSpace hf) (hU₀.inter hO) (subset_inter hbU₀ hbO)
    (hΓ.mono inter_subset_left) (fun z hz => hΓd z hz.1) (fun z hz => hΓo z hz.1) hrn hg hgΓ
  obtain ⟨f', hf', hvec⟩ := hg.exists_bundleMap_of_isStructure hL
  -- the agreement near the levels
  obtain ⟨δ, hδ, hδC⟩ := hU₁.isClosed_compl.isCompact.exists_forall_le'
    (f := fun x => min ((F x).2 - a) (b - (F x).2))
    (by have := hFs.continuous; fun_prop) (a := 0) fun x hx =>
      lt_min (sub_pos.2 ((hFt x).2 fun h => hx (hbU₁ h)).1)
        (sub_pos.2 ((hFt x).2 fun h => hx (hbU₁ h)).2)
  obtain ⟨ε₁, hε₁, hε₁Γ⟩ := hΓsurj U₁ hU₁ hbU₁
  set ε := min (min δ ε₁) (m - a)
  have hε : 0 < ε := lt_min (lt_min hδ hε₁) (sub_pos.2 ham)
  have hεδ : ε ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hε₁' : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hεm : ε ≤ m - a := min_le_right _ _
  have hnear {w} hwI hw : w ∈ bundleGraph f' ↔ w ∈ bundleGraph f :=
    mem_bundleGraph_iff_near hf hg hf' hvec hrn
      (fun x hx => hgΓ x (hU₁U hx)) (fun x hx => (hΓt x (hU₁U hx).1).1) hLΓ hΓb (ε := ε)
      (fun x hx => le_min_iff.1 (hεδ.trans (hδC x hx)))
      (fun y hy hI hn => (hε₁Γ y hy hI (hn.imp (fun h => h.trans_le (by linarith))
        fun h => lt_of_le_of_lt (by linarith) h)).imp fun x hx => ⟨hx.1.2, hx.2⟩) (w := w) hwI hw
  -- the bordism
  obtain ⟨W₀, hW₀⟩ := exists_bordism_endGlue hAB hAt hBt hg hf' hε (by linarith)
    (fun w hI h => (hnear hI (Or.inl h)).trans (hEA w (by linarith)))
    fun w hI h => (hnear hI (Or.inr h)).trans (hEB w (by linarith))
  have hslice : ∀ s, slice W₀.graph s = range fun x => toInfinity (F x) := fun s => by
    rw [hW₀]
    refine slice_endGlue_slab ham hmb hEA hEB f' hrn hbU₁ (fun x hx => hgΓ x (hU₁U hx))
      (fun x hx => (hΓt x (hbU₀ hx)).1) hΓb (fun y hy ht => ?_) s
    obtain ⟨x, ⟨-, hx⟩, hxy⟩ := hε₁Γ y hy
      (by rcases ht with ht | ht <;> constructor <;> linarith)
      (by rcases ht with ht | ht <;> [left; right] <;> linarith)
    exact ⟨x, hx, hxy⟩
  let e : ReferenceEmbedding W.carrier :=
    { dim := n
      toFun := F
      lower := a
      upper := b
      contMDiff := hFs
      injective := hFi
      immersion := hFd
      mem_Ioo := fun x hx => (hFt x).2 hx }
  refine ⟨W₀, isPositiveBordism_of_isPreconnected_slice (fun s => ?_) fun s => ?_,
    W.carrier, _, _, inferInstance, inferInstance, inferInstance,
    { base := W₀
      emb := e
      lower_eq := rfl
      upper_eq := rfl
      boundary_time := fun x hx => by
        show (F x).2 = a ∨ (F x).2 = b
        rw [congrArg Prod.snd (hgΓ x ⟨hbU₀ hx, hbO hx⟩ (ExtSimplex.vertex 0))]
        exact hΓb x hx
      slice_base := hslice }, nS, rfl, hWS⟩
  · rw [hslice s]
    exact (isConnected_range (continuous_toInfinity.comp hFs.continuous)).isPreconnected
  · exact ⟨p₁, mem_slice_iff.2 ⟨w₁, hW₀ ▸ Or.inr ⟨hw₁, hw₁b⟩, hw₁p, hw₁t, Subsingleton.elim _ _⟩,
      hp₁b.trans (hBt s).symm⟩

end StableMappingClass.HomSpaces
