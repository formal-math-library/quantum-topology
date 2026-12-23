/-
The triangulation of a compact part that is a union of closed simplices.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Composition.GluedTriangulation
import Canon.Lemmas.Triangulation.Realization

/-!
# The triangulation of a subspace by a subcomplex

Let a compact space be mapped continuously and injectively into a triangulated Hausdorff space,
onto the points whose carriers lie in a family `F` of simplices which is closed under faces.
Then it is triangulated by `F`, with the vertices of `F` in their order.

## Main results

* `exists_subTriangulation`: this triangulation.
* `exists_map_eq_of_carrier`: a point carried by the image of a simplex is an image.
* `mem_of_carrier_eq`: a closed set with the open simplex contains the closed one.
-/

noncomputable section

open Set Function Topology

namespace ShortProofs.TuraevViroExtended

/-- A point whose carrier is the image of `u` is the image of a point carried by `u`. -/
theorem exists_map_eq_of_carrier {m n : ℕ} {k : Fin m → Fin n} (hk : Injective k)
    {z : stdSimplex ℝ (Fin n)} {u : Finset (Fin m)} (h : carrier z = u.image k) :
    ∃ x : stdSimplex ℝ (Fin m), carrier x = u ∧ stdSimplex.map k x = z := by
  have hsub : ∀ i, z i ≠ 0 → i ∈ range k := fun i hi => by
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 (h ▸ mem_carrier.2 hi)
    exact ⟨j, hj⟩
  have hw : (fun j => z (k j)) ∈ stdSimplex ℝ (Fin m) := by
    refine ⟨fun j => z.2.1 (k j), Eq.trans ?_ z.2.2⟩
    exact Fintype.sum_of_injective k hk _ _ (fun i hi => by_contra fun hz => hi (hsub i hz))
      fun _ => rfl
  have hmap : stdSimplex.map k ⟨_, hw⟩ = z := by
    refine stdSimplex.ext (funext fun i => ?_)
    by_cases hi : i ∈ range k
    · obtain ⟨j, rfl⟩ := hi
      exact map_apply_injective hk ⟨_, hw⟩ j
    · refine Eq.trans ?_ (show (0 : ℝ) = z i from (by_contra fun hz => hi (hsub i (Ne.symm hz))))
      exact by_contra fun hz => hi ((exists_of_map_ne_zero hz).elim fun j hj => ⟨j, hj.1⟩)
  exact ⟨⟨_, hw⟩, Finset.image_injective hk (by rw [← carrier_map hk, hmap, h]), hmap⟩

/-- A simplex carries some point. -/
theorem exists_carrier_eq {m : ℕ} {u : Finset (Fin m)} (hu : u.Nonempty) :
    ∃ x : stdSimplex ℝ (Fin m), carrier x = u := by
  classical
  refine ⟨⟨fun i => if i ∈ u then (u.card : ℝ)⁻¹ else 0, fun i => ?_, ?_⟩, ?_⟩
  · show 0 ≤ if i ∈ u then (u.card : ℝ)⁻¹ else 0
    split_ifs <;> positivity
  · rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 hu.card_pos.ne')]
  · ext i
    rw [mem_carrier]
    show (if i ∈ u then (u.card : ℝ)⁻¹ else 0) ≠ 0 ↔ i ∈ u
    split_ifs with hi
    · simp [hi, hu.card_pos.ne']
    · simp [hi]

/-- A closed set which holds all points carried exactly by a simplex holds its faces. -/
theorem mem_of_carrier_eq {X : Type*} [TopologicalSpace X] (U : TriangulationB X) {C : Set X}
    (hC : IsClosed C) {c : Finset (Fin U.numVertices)}
    (h : ∀ (z : stdSimplex ℝ (Fin U.numVertices))
      (hz : (z : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization),
      carrier z = c → U.toHomeomorph ⟨_, hz⟩ ∈ C)
    {z : stdSimplex ℝ (Fin U.numVertices)}
    (hz : (z : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization) (hsub : carrier z ⊆ c)
    (hc : c ∈ U.faces) : U.toHomeomorph ⟨_, hz⟩ ∈ C := by
  obtain ⟨z₀, hz₀⟩ := exists_carrier_eq (U.nonempty_of_mem c hc)
  have hcomb : ∀ ε : Icc (0 : ℝ) 1,
      (fun i => (1 - (ε : ℝ)) * z i + (ε : ℝ) * z₀ i) ∈ stdSimplex ℝ (Fin U.numVertices) :=
    fun ε => ⟨fun i => by
      have h1 := z.2.1 i
      have h2 := z₀.2.1 i
      have h3 := ε.2.1
      have h4 : 0 ≤ 1 - (ε : ℝ) := by linarith [ε.2.2]
      positivity, by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h1 : ∑ i, z i = 1 := z.2.2
      have h2 : ∑ i, z₀ i = 1 := z₀.2.2
      rw [h1, h2]
      ring⟩
  let γ : Icc (0 : ℝ) 1 → stdSimplex ℝ (Fin U.numVertices) := fun ε => ⟨_, hcomb ε⟩
  have hγc : ∀ ε, carrier (γ ε) ⊆ c := fun ε i hi => by
    by_contra hic
    have h1 : z.1 i = 0 := by_contra fun h => hic (hsub (mem_carrier.2 h))
    have h2 : z₀.1 i = 0 := by_contra fun h => hic (hz₀ ▸ mem_carrier.2 h)
    exact mem_carrier.1 hi (show (1 - (ε : ℝ)) * z.1 i + (ε : ℝ) * z₀.1 i = 0 by simp [h1, h2])
  have hγm : ∀ ε, (γ ε : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization := fun ε =>
    (mem_stdRealization_iff U.complex _).2 (U.down_closed c hc _ (hγc ε) (carrier_nonempty _))
  let F : Icc (0 : ℝ) 1 → X := fun ε => U.toHomeomorph ⟨_, hγm ε⟩
  have hF : Continuous F := U.toHomeomorph.continuous.comp (Continuous.subtype_mk
    (continuous_pi fun i => show Continuous fun ε : Icc (0 : ℝ) 1 =>
      (1 - (ε : ℝ)) * z.1 i + (ε : ℝ) * z₀.1 i by fun_prop) _)
  have hpos : ∀ ε : Icc (0 : ℝ) 1, 0 < (ε : ℝ) → F ε ∈ C := fun ε hε =>
    h (γ ε) (hγm ε) (Finset.Subset.antisymm (hγc ε) fun i hi => mem_carrier.2 (ne_of_gt (by
      have h1 : 0 ≤ z i := z.2.1 i
      have h2 : 0 < z₀ i := lt_of_le_of_ne (z₀.2.1 i) (Ne.symm (mem_carrier.1 (hz₀.symm ▸ hi)))
      have h3 : 0 ≤ 1 - (ε : ℝ) := by linarith [ε.2.2]
      show 0 < (1 - (ε : ℝ)) * z i + (ε : ℝ) * z₀ i
      positivity)))
  have h0 : (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1) ∈
      closure {ε : Icc (0 : ℝ) 1 | 0 < (ε : ℝ)} := by
    refine mem_closure_of_tendsto (b := Filter.atTop)
      (f := fun n : ℕ => (⟨1 / (n + 1 : ℝ), by positivity,
        (div_le_one (by positivity)).2 (by simp)⟩ : Icc (0 : ℝ) 1)) ?_
      (Filter.Eventually.of_forall fun n => show 0 < 1 / (n + 1 : ℝ) by positivity)
    exact tendsto_subtype_rng.2 tendsto_one_div_add_atTop_nhds_zero_nat
  have := (hC.preimage hF).closure_subset_iff.2 (fun ε hε => hpos ε hε) h0
  have he : γ ⟨0, left_mem_Icc.2 zero_le_one⟩ = z :=
    stdSimplex.ext (funext fun i => show (1 - (0 : ℝ)) * z i + 0 * z₀ i = z i by simp)
  rw [show (⟨(z : Fin U.numVertices → ℝ), hz⟩ : U.complex.stdRealization) =
    ⟨_, hγm ⟨0, left_mem_Icc.2 zero_le_one⟩⟩ from
      Subtype.ext (congrArg Subtype.val he).symm]
  exact this

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [CompactSpace Y]

/-- **The subspace is triangulated by the subcomplex**, with the vertices in their order. -/
theorem exists_subTriangulation (V : TriangulationB X) {ι : Y → X} (hι : Continuous ι)
    (hi : Injective ι) (F : Set (Finset (Fin V.numVertices))) (hFV : ∀ s ∈ F, s ∈ V.faces)
    (hdown : ∀ s ∈ F, ∀ t : Finset (Fin V.numVertices), t ⊆ s → t.Nonempty → t ∈ F)
    (hrange : ∀ (z : stdSimplex ℝ (Fin V.numVertices))
      (hz : (z : Fin V.numVertices → ℝ) ∈ V.complex.stdRealization),
      V.toHomeomorph ⟨_, hz⟩ ∈ range ι ↔ carrier z ∈ F) :
    ∃ (U : TriangulationB Y) (k : Fin U.numVertices → Fin V.numVertices), StrictMono k ∧
      (∀ v, v ∈ range k ↔ {v} ∈ F) ∧ (∀ s, s ∈ U.faces ↔ s.image k ∈ F) ∧
      ∀ (x : stdSimplex ℝ (Fin U.numVertices))
        (hx : (x : Fin U.numVertices → ℝ) ∈ U.complex.stdRealization),
        ∃ hy : (stdSimplex.map k x : Fin V.numVertices → ℝ) ∈ V.complex.stdRealization,
          V.toHomeomorph ⟨_, hy⟩ = ι (U.toHomeomorph ⟨_, hx⟩) := by
  classical
  let W := Finset.univ.filter fun v => ({v} : Finset _) ∈ F
  let k : Fin W.card → Fin V.numVertices := W.orderEmbOfFin rfl
  have hk : StrictMono k := (W.orderEmbOfFin rfl).strictMono
  have hkr : ∀ v, v ∈ range k ↔ {v} ∈ F := fun v => by
    show v ∈ range (W.orderEmbOfFin (rfl : W.card = W.card)) ↔ _
    rw [Finset.range_orderEmbOfFin]
    simp [W]
  let L : AbstractSimplicialComplex (Fin W.card) :=
    { faces := {s | s.image k ∈ F}
      isRelLowerSet_faces := fun s hs =>
        ⟨Finset.image_nonempty.1 (V.nonempty_of_mem _ (hFV _ hs)),
          fun t hts ht => hdown _ hs _ (Finset.image_subset_image hts) (ht.image k)⟩
      singleton_mem := fun u => by
        show ({u} : Finset _).image k ∈ F
        rw [Finset.image_singleton]
        exact (hkr _).1 (mem_range_self u) }
  let pt : L.stdRealization → stdSimplex ℝ (Fin W.card) := fun y =>
    ⟨y.1, L.realization_subset_stdSimplex y.2⟩
  have hcar : ∀ y, carrier (stdSimplex.map k (pt y)) ∈ F := fun y => by
    rw [carrier_map hk.injective]
    exact (mem_stdRealization_iff L (pt y)).1 y.2
  have hmem : ∀ y, (stdSimplex.map k (pt y) : Fin V.numVertices → ℝ) ∈ V.complex.stdRealization :=
    fun y => (mem_stdRealization_iff V.complex _).2 (hFV _ (hcar y))
  choose G hG using fun y => (hrange _ (hmem y)).2 (hcar y)
  have hGc : Continuous G := (hι.isClosedEmbedding hi).isEmbedding.continuous_iff.2
    (Continuous.congr (V.toHomeomorph.continuous.comp (Continuous.subtype_mk
      (continuous_subtype_val.comp ((stdSimplex.continuous_map k).comp
        (continuous_subtype_val.subtype_mk _))) hmem)) fun y => (hG y).symm)
  have hGi : Injective G := fun y y' h => by
    have h1 := congrArg Subtype.val (V.toHomeomorph.injective
      ((hG y).symm.trans ((congrArg ι h).trans (hG y'))))
    refine Subtype.ext (funext fun u => ?_)
    exact (map_apply_injective hk.injective (pt y) u).symm.trans
      ((congrFun h1 (k u)).trans (map_apply_injective hk.injective (pt y') u))
  have hGs : Surjective G := fun p => by
    set z := V.toHomeomorph.symm (ι p) with hzdef
    let zz : stdSimplex ℝ (Fin V.numVertices) :=
      ⟨z.1, V.complex.realization_subset_stdSimplex z.2⟩
    have hz : carrier zz ∈ F :=
      (hrange zz z.2).1 ⟨p, (V.toHomeomorph.apply_symm_apply (ι p)).symm⟩
    have hsub : ∀ i, z.1 i ≠ 0 → i ∈ range k := fun i h => (hkr i).2
      (hdown _ hz _ (Finset.singleton_subset_iff.2 (mem_carrier.2 h)) (Finset.singleton_nonempty i))
    have hw : (fun u => z.1 (k u)) ∈ stdSimplex ℝ (Fin W.card) := by
      refine ⟨fun u => zz.2.1 (k u), Eq.trans ?_ zz.2.2⟩
      exact Fintype.sum_of_injective k hk.injective _ _
        (fun i hik => by_contra fun h => hik (hsub i h)) fun _ => rfl
    have hmap : stdSimplex.map k ⟨_, hw⟩ = zz := by
      apply Subtype.ext
      funext i
      by_cases hir : i ∈ range k
      · obtain ⟨u, rfl⟩ := hir
        exact map_apply_injective hk.injective ⟨_, hw⟩ u
      · rw [show zz.1 i = 0 from by_contra fun h => hir (hsub i h)]
        exact by_contra fun h => hir ((exists_of_map_ne_zero h).elim fun j hj => ⟨j, hj.1⟩)
    have hwL : (fun u => z.1 (k u)) ∈ L.stdRealization := by
      refine (mem_stdRealization_iff L ⟨_, hw⟩).2 (show _ ∈ F from ?_)
      rw [← carrier_map hk.injective, hmap]
      exact hz
    refine ⟨⟨_, hwL⟩, hi ?_⟩
    rw [hG, ← V.toHomeomorph.apply_symm_apply (ι p)]
    exact congrArg V.toHomeomorph
      (Subtype.ext (congrArg (fun w : stdSimplex ℝ (Fin V.numVertices) => w.1) hmap))
  have : CompactSpace L.stdRealization :=
    isCompact_iff_compactSpace.1 ((Set.toFinite L.faces).isCompact_biUnion fun s _ =>
      (isCompact_stdSimplex ℝ (Fin W.card)).of_isClosed_subset
        (by
          simp only [AbstractSimplicialComplex.closedFace, ofPred_and, ofPred_forall]
          exact (isClosed_stdSimplex ℝ _).inter (isClosed_iInter fun i => isClosed_iInter fun _ =>
            isClosed_eq (continuous_apply i) continuous_const))
        fun x hx => hx.1)
  have : T2Space Y := (hι.isClosedEmbedding hi).isEmbedding.t2Space
  refine ⟨TriangulationB.ofHomeomorph L (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective G ⟨hGi, hGs⟩) hGc), k, hk, hkr, fun s => Iff.rfl, fun x hx => ?_⟩
  exact ⟨hmem ⟨_, hx⟩, (hG ⟨_, hx⟩).symm⟩

end ShortProofs.TuraevViroExtended
