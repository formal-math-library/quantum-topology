import Canon.Lemmas.BordismPresentation.StringNet.Marked.NearMarked
import Canon.Lemmas.Published5.StringNet.Expansion

/-!
# String nets with marked points as string nets with legs

Small squares are taken out of a surface round its marked points.  The graphs on the rest of the
surface whose legs start at the marked points and run straight out of the squares are graphs with
marked points.  The string-net space of these legs is the string-net space with marked points,
whatever the size of the squares.

## Main definitions

* `Published5.StringNet.toMarked`: the map that reads a graph with legs as one with marked points.

## Main results

* `Published5.StringNet.bijective_toMarked`: it is an isomorphism.
-/

open CategoryTheory MonoidalCategory Set Filter Topology
open BordismPresentation.StringNet BordismPresentation.StringNets
open scoped Manifold

universe w s v u

namespace Published5.StringNet

section Image

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' : Set S} {V : LegFamily C U} {V' : LegFamily C U'} {φ : S ≃ₜ S}

/-- A homeomorphism that carries the legs of a boundary value to those of another one carries graphs
to graphs. -/
theorem exists_mapLegs (hφ : IsSurfaceAut σ φ) (hU : MapsTo φ U U')
    (hV : (mapData φ (strands V.1)).AgreeOutside (strands V'.1) ∅) (Γ : GraphWithLegs σ U V) :
    ∃ Γ' : GraphWithLegs σ U' V', Γ'.toGraphData = mapData φ Γ.toGraphData := by
  obtain ⟨K, hKU, hK, ha⟩ := Γ.agree
  exact ⟨⟨mapGraph hφ (mapsTo_univ _ _) Γ.toColouredGraph, φ '' K, (hU.mono_left hKU).image_subset,
    hK.image φ.continuous, AgreeOutside.trans (AgreeOutside.mapData ha)
      (agreeOutside_mono (empty_subset _) hV)⟩, rfl⟩

/-- Such a homeomorphism carries string nets to string nets. -/
theorem exists_mapSpace (k : Type w) [Field k] [Linear k C] [PivotalCategoryB C]
    (hφ : IsSurfaceAut σ φ) (hU : MapsTo φ U U')
    (hV : (mapData φ (strands V.1)).AgreeOutside (strands V'.1) ∅) :
    ∃ f : SpaceWithLegs k σ U V →ₗ[k] SpaceWithLegs k σ U' V', ∀ Γ Γ',
      Γ'.toGraphData = mapData φ Γ.toGraphData →
        f (SpaceWithLegs.mk k Γ) = SpaceWithLegs.mk k Γ' := by
  choose F hF using exists_mapLegs (σ := σ) hφ hU hV
  refine ⟨Submodule.liftQ _ (Finsupp.linearCombination k fun Γ => SpaceWithLegs.mk k (F Γ))
    (Submodule.span_le.2 fun c hc => ?_), fun Γ Γ' hΓ => ?_⟩
  · obtain ⟨n, x, Γ, M, d, y, hd, hy, ha, h0, rfl⟩ := hc
    simpa [map_sum] using SpaceWithLegs.sum_smul_mk k ((hφ.disc hd).mono hU.image_subset)
      (fun i => (hF (Γ i)).symm ▸ HasValue.mapData φ.injective (hy i))
      (fun i j => by rw [hF, hF, image_comp]; exact AgreeOutside.mapData (ha i j)) h0
  · refine (Submodule.liftQ_apply _ _ _).trans ?_
    rw [Finsupp.linearCombination_single, one_smul,
      GraphWithLegs.ext_toGraphData ((hF Γ).trans hΓ.symm)]

end Image

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {A : Type*} {h : A → ℂ → S}
  {r t : ℝ}

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
theorem straightLeg_zero (g : ℂ → S) : straightLeg g 0 = g squareCentre := by
  rw [straightLeg, add_zero]

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- The marked points are in none of the parts. -/
theorem straightLeg_zero_notMem (hr : 0 ≤ r) (a : A) : straightLeg (h a) 0 ∉ outerPart h r := by
  rw [outerPart, notMem_compl_iff, straightLeg_zero]
  exact mem_iUnion.2 ⟨a, squareCentre, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
theorem outerPart_subset (hr : 0 ≤ r) :
    outerPart h r ⊆ (range fun a => straightLeg (h a) 0)ᶜ := by
  rintro x hx ⟨a, rfl⟩
  exact straightLeg_zero_notMem hr a hx

/-- A compact set off the squares is off somewhat larger squares. -/
theorem eventually_subset_outerPart [Finite A] (hd : ∀ a, IsEmbeddedDisc σ univ (h a))
    (hr : r < 1 / 2) {K : Set S} (hK : IsCompact K) (hKr : K ⊆ outerPart h r) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), K ⊆ outerPart h (r + ε) := by
  have := σ.t2Space
  have key : ∀ a, ∃ η, r < η ∧ ∀ z ∈ unitSquare, h a z ∈ K →
      η ≤ max |z.re - 1 / 2| |z.im - 1 / 2| := fun a => by
    have hc : IsCompact (unitSquare ∩ h a ⁻¹' K) := isCompact_unitSquare.of_isClosed_subset
      ((continuousOn_disc (hd a)).preimage_isClosed_of_isClosed isCompact_unitSquare.isClosed
        hK.isClosed) inter_subset_left
    obtain ⟨η, hη, h'⟩ := hc.exists_forall_le' (f := fun z : ℂ => max |z.re - 1 / 2| |z.im - 1 / 2|)
      (by fun_prop) (a := r) fun z hz => by
        by_contra! hlt
        have h1 := abs_le.1 ((le_max_left _ _).trans hlt)
        have h2 := abs_le.1 ((le_max_right _ _).trans hlt)
        refine hKr hz.2 (mem_iUnion.2 ⟨a, z, ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩) <;> simp <;>
          linarith [h1.1, h1.2, h2.1, h2.2]
    exact ⟨η, hη, fun z hz hzK => h' z ⟨hz, hzK⟩⟩
  choose η hη hle using key
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ a, ε < η a - r := eventually_all.2 fun a =>
    mem_of_superset (Ioo_mem_nhdsGT (sub_pos.2 (hη a))) fun ε hε => hε.2
  filter_upwards [h1, Ioo_mem_nhdsGT (sub_pos.2 hr)] with ε hε h2 x hx hm
  obtain ⟨a, z, ⟨⟨h3, h4⟩, h5, h6⟩, rfl⟩ := mem_iUnion.1 hm
  simp only at h3 h4 h5 h6
  have h7 := hle a z ⟨⟨by linarith [h2.2], by linarith [h2.2]⟩, by linarith [h2.2],
    by linarith [h2.2]⟩ hx
  have h8 := hε a
  exact (h7.trans (max_le (abs_le.2 ⟨by linarith, by linarith⟩)
    (abs_le.2 ⟨by linarith, by linarith⟩) : _ ≤ r + ε)).not_gt (by linarith)

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C] [RightRigidCategory C]
  [Fintype A]

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- A graph with straight legs is a graph with marked points. -/
theorem isMarkedGraph_of_occurs (hr : 0 ≤ r) (V : A → C) {G : GraphData C S} {K : Set S}
    (hK : K ⊆ outerPart h r) (ha : (strands (straightLegs h V)).OccursOutside G K) :
    IsMarkedGraph (range fun a => straightLeg (h a) 0) (fun a => straightLeg (h a)) V G := by
  refine ⟨fun a => ?_, fun x hx _ => hx⟩
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem (show (straightLeg (h a), V a) ∈ straightLegs h V from
    List.mem_map.2 ⟨a, by simp, rfl⟩)
  have h1 : (straightLegs h V)[i].1 = straightLeg (h a) := congrArg Prod.fst e
  have h2 : (straightLegs h V)[i].2 = V a := congrArg Prod.snd e
  obtain ⟨p, hp, he, hc, hg⟩ := ha.2 (strandEnd (straightLegs h V) ⟨i, hi⟩ true) (by
    rw [vertex_strandEnd]
    exact fun hm => straightLeg_zero_notMem (h := h) hr a (h1 ▸ hK hm))
  obtain ⟨⟨f, b⟩, ha', ε, hε, ψ, h0, hm, hco, hI, hψ⟩ := hg 0 (⟨i, hi⟩, true)
    (by rw [halfEdges_strandEnd]; rfl)
  rw [GraphData.ends, halfEdges_strandEnd] at he
  obtain ⟨q, hq, hq'⟩ := List.map_eq_singleton_iff.1
    (show (G.halfEdges p).map (fun a => (G.colour a.1, a.2)) = [((straightLegs h V)[i].2, true)]
      from he.symm)
  obtain rfl : q = (f, b) := by simpa [hq] using ha'
  obtain ⟨hcol, rfl⟩ := Prod.mk.inj hq'
  refine ⟨p, f, hp.trans ((vertex_strandEnd _ _ _).trans (congrFun h1 _)), hq, ?_, hcol.trans h2,
    ε, hε, ψ, h0, hm, hco, hI, fun t ht => (hψ t ht).trans (congrFun h1 t)⟩
  rw [← hc]
  exact Limits.zero_comp

variable (hd : ∀ a, IsEmbeddedDisc σ univ (h a))
  (hdis : Pairwise fun a b => Disjoint (h a '' unitSquare) (h b '' unitSquare)) (V : A → C)

/-- The straight legs as a boundary value of the surface without the squares. -/
noncomputable abbrev straightValue (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) : LegFamily C (outerPart h r) :=
  ⟨straightLegs h V, isLegFamily_straightLegs hd hdis hr V⟩

variable {V}

/-- A graph with straight legs as a graph with marked points. -/
def markedOf (hr : r ∈ Ioo (0 : ℝ) (1 / 2))
    (Γ : GraphWithLegs σ (outerPart h r) (straightValue hd hdis V hr)) :
    MarkedGraph σ (range fun a => straightLeg (h a) 0) (fun a => straightLeg (h a)) V :=
  ⟨Γ.toColouredGraph, let ⟨_, hK, _, ha⟩ := Γ.agree; isMarkedGraph_of_occurs hr.1.le V hK ha.2⟩

theorem markedOf_injective (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) :
    Function.Injective (markedOf (V := V) hd hdis hr) := fun _ _ e =>
  GraphWithLegs.ext_toGraphData (congrArg (fun G => G.1.toGraphData) e)

/-- **A graph with marked points is a graph with straight legs** off small squares. -/
theorem eventually_exists_markedOf
    (G : MarkedGraph σ (range fun a => straightLeg (h a) 0) (fun a => straightLeg (h a)) V) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ht : t ∈ Ioo (0 : ℝ) (1 / 2), ∃ Γ, markedOf hd hdis ht Γ = G := by
  have hL := isLegFamily_straightLegs hd hdis (r := 1 / 4) ⟨by norm_num, by norm_num⟩ V
  have hv : Function.Injective fun a => straightLeg (h a) 0 := fun a b e => by
    by_contra hab
    simp only [straightLeg_zero] at e
    have hs := openUnitSquare_subset squareCentre_mem
    exact disjoint_left.1 (hdis hab) ⟨_, hs, rfl⟩ (e ▸ ⟨_, hs, rfl⟩)
  filter_upwards [eventually_agree_strands G.2 hd (fun a => (straightLeg_zero _).symm) hv hL.2.1
    (fun p hp => ⟨continuousOn_iff_continuous_domRestrict.2 (hL.2.2 p hp).1.1, (hL.2.2 p hp).2.1⟩)
    fun a => List.mem_map.2 ⟨a, by simp, rfl⟩] with t ⟨K, hK, hKc, ha⟩ ht
  exact ⟨⟨G.1, K, hK, hKc, ha⟩, rfl⟩

variable (k : Type w) [Field k] [Linear k C] [PivotalCategoryB C]

/-- The string nets with straight legs as string nets with marked points. -/
noncomputable def toMarked (hr : r ∈ Ioo (0 : ℝ) (1 / 2)) :
    SpaceWithLegs k σ (outerPart h r) (straightValue hd hdis V hr) →ₗ[k]
      MarkedSpace k σ (range fun a => straightLeg (h a) 0) (fun a => straightLeg (h a)) V :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain k k (markedOf hd hdis hr)) (Submodule.span_le.2 (by
    rintro _ ⟨n, x, G, M, d, y, hd', hy, ha, h0, rfl⟩
    exact Submodule.subset_span ⟨n, x, fun i => markedOf hd hdis hr (G i), M, d, y,
      hd'.mono (outerPart_subset hr.1.le), hy, ha, h0,
      by simp [map_sum, Finsupp.lmapDomain_apply]⟩))

theorem toMarked_mk (hr : r ∈ Ioo (0 : ℝ) (1 / 2))
    (Γ : GraphWithLegs σ (outerPart h r) (straightValue hd hdis V hr)) :
    toMarked hd hdis k hr (SpaceWithLegs.mk k Γ) = markedMk k (markedOf hd hdis hr Γ) := by
  refine (Submodule.mapQ_apply _ _ _ _).trans ?_
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

variable {k}

/-- **Null combinations of graphs with marked points** are null combinations of graphs with straight
legs off small squares. -/
theorem eventually_exists_null
    {d : MarkedGraph σ (range fun a => straightLeg (h a) 0) (fun a => straightLeg (h a)) V →₀ k}
    (hd' : d ∈ markedNull k σ (range fun a => straightLeg (h a) 0) (fun a => straightLeg (h a)) V) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ht : t ∈ Ioo (0 : ℝ) (1 / 2),
      ∃ e ∈ nullWithLegs k σ (outerPart h t) (straightValue hd hdis V ht),
        e.mapDomain (markedOf hd hdis ht) = d := by
  induction hd' using Submodule.span_induction with
  | mem d hd' =>
    obtain ⟨n, x, G, M, g, y, hg, hy, ha, h0, rfl⟩ := hd'
    filter_upwards [eventually_all.2 fun i => eventually_exists_markedOf hd hdis (G i),
      eventually_isEmbeddedDisc (P := range fun a => straightLeg (h a) 0) hd
        (fun a => ⟨a, straightLeg_zero _⟩) hg] with t hG hD ht
    choose Γ hΓ using fun i => hG i ht
    have hΓ' : ∀ i, (Γ i).toGraphData = (G i).1.toGraphData := fun i => by rw [← hΓ i]; rfl
    exact ⟨∑ i, Finsupp.single (Γ i) (x i), Submodule.subset_span ⟨n, x, Γ, M, g, y, hD,
      fun i => hΓ' i ▸ hy i, fun i j => by rw [hΓ', hΓ']; exact ha i j, h0, rfl⟩, by
        simp [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single, hΓ]⟩
  | zero => exact .of_forall fun t ht => ⟨0, zero_mem _, Finsupp.mapDomain_zero⟩
  | add d d' _ _ h1 h2 =>
    filter_upwards [h1, h2] with t h1 h2 ht
    obtain ⟨e, he, rfl⟩ := h1 ht
    obtain ⟨e', he', rfl⟩ := h2 ht
    exact ⟨e + e', add_mem he he', Finsupp.mapDomain_add⟩
  | smul c d _ h1 =>
    filter_upwards [h1] with t h1 ht
    obtain ⟨e, he, rfl⟩ := h1 ht
    exact ⟨c • e, Submodule.smul_mem _ c he, Finsupp.mapDomain_smul c e⟩

/-- **The string nets with straight legs are the string nets with marked points.** -/
theorem bijective_toMarked (hC : IsUnitCentral C) (hr : r ∈ Ioo (0 : ℝ) (1 / 2))
    (hr' : r < 3 / 16) : Function.Bijective (toMarked (V := V) hd hdis k hr) := by
  have hsub : ∀ {t}, t ≤ r → outerPart h r ⊆ outerPart h t := fun {t} ht =>
    compl_subset_compl.2 (iUnion_mono fun a => image_mono
      (centredBox_subset (by simpa using ht) (by simpa using ht)))
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun z => ?_⟩
  · obtain ⟨n, c, Γ, rfl⟩ := SpaceWithLegs.exists_sum x
    have hnull : ∑ i, Finsupp.single (markedOf hd hdis hr (Γ i)) (c i) ∈
        markedNull k σ (range fun a => straightLeg (h a) 0) (fun a => straightLeg (h a)) V := by
      rw [← Submodule.ker_mkQ (markedNull k σ (range fun a => straightLeg (h a) 0)
        (fun a => straightLeg (h a)) V), LinearMap.mem_ker, map_sum, ← hx, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, toMarked_mk, markedMk, ← map_smul, Finsupp.smul_single_one]
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, ∃ K ⊆ outerPart h (r + ε), IsCompact K ∧
        (Γ i).AgreeOutside (strands (straightLegs h V)) K := eventually_all.2 fun i => by
      obtain ⟨K, hK, hKc, ha⟩ := (Γ i).agree
      filter_upwards [eventually_subset_outerPart hd hr.2 hKc hK] with ε hε
      exact ⟨K, hε, hKc, ha⟩
    obtain ⟨ε, hεK, hε⟩ := (hev.and (Ioo_mem_nhdsGT (sub_pos.2 hr'))).exists
    obtain ⟨t, ht1, ht⟩ := ((eventually_exists_null hd hdis hnull).and
      (Ioo_mem_nhdsGT hr.1)).exists
    have ht' : t ∈ Ioo (0 : ℝ) (1 / 2) := ⟨ht.1, ht.2.trans hr.2⟩
    obtain ⟨e, he, hed⟩ := ht1 ht'
    let Δ : Fin n → GraphWithLegs σ (outerPart h t) (straightValue hd hdis V ht') := fun i =>
      ⟨(Γ i).toColouredGraph, let ⟨K, hK, h'⟩ := (Γ i).agree; ⟨K, hK.trans (hsub ht.2.le), h'⟩⟩
    have he' : e = ∑ i, Finsupp.single (Δ i) (c i) :=
      Finsupp.mapDomain_injective (markedOf_injective hd hdis ht') (hed.trans (by
        simp only [Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
        rfl))
    have h0 : ∑ i, c i • SpaceWithLegs.mk k (Δ i) = 0 := by
      rw [← SpaceWithLegs.mk_sum, Submodule.Quotient.mk_eq_zero, ← he']
      exact he
    obtain ⟨Φ, hΦ, hU, hV, hmove⟩ := exists_expansion hd hdis k hC V ht.1 hr' hε.1
    obtain ⟨f, hf⟩ := exists_mapSpace (V := straightValue hd hdis V ht')
      (V' := straightValue hd hdis V hr) k hΦ hU hV
    choose Γ' hΓ' hcl using fun i => hmove hr (by linarith [hε.2]) (Γ i) (hεK i)
    calc ∑ i, c i • SpaceWithLegs.mk k (Γ i) = f (∑ i, c i • SpaceWithLegs.mk k (Δ i)) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, hf (Δ i) (Γ' i) (hΓ' i), hcl]
      _ = 0 := by rw [h0, map_zero]
  · obtain ⟨l, rfl⟩ := Submodule.mkQ_surjective _ z
    induction l using Finsupp.induction_linear with
    | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
    | add l l' h1 h2 =>
      obtain ⟨x, hx⟩ := h1
      obtain ⟨y, hy⟩ := h2
      exact ⟨x + y, by rw [map_add, hx, hy, map_add]⟩
    | single G c =>
      obtain ⟨t, ht1, ht⟩ := ((eventually_exists_markedOf hd hdis G).and
        (Ioo_mem_nhdsGT hr.1)).exists
      have ht' : t ∈ Ioo (0 : ℝ) (1 / 2) := ⟨ht.1, ht.2.trans hr.2⟩
      obtain ⟨Γ, hΓ⟩ := ht1 ht'
      obtain ⟨K, hK, hKc, ha⟩ := Γ.agree
      obtain ⟨ε, hεK, hε⟩ := ((eventually_subset_outerPart hd ht'.2 hKc hK).and
        (Ioo_mem_nhdsGT (sub_pos.2 (ht.2.trans hr')))).exists
      obtain ⟨Φ, hΦ, hU, hV, hmove⟩ := exists_expansion hd hdis k hC V ht.1 hr' hε.1
      obtain ⟨Γ', hΓ', hcl⟩ := hmove ht' (by linarith [hε.2]) Γ ⟨K, hεK, hKc, ha⟩
      obtain ⟨Γ'', hΓ''⟩ := exists_mapLegs (V := straightValue hd hdis V ht')
        (V' := straightValue hd hdis V hr) hΦ hU hV Γ
      refine ⟨c • SpaceWithLegs.mk k Γ'', ?_⟩
      have e : markedOf hd hdis hr Γ'' = markedOf hd hdis ht' Γ' :=
        Subtype.ext (colouredGraph_ext (hΓ''.trans hΓ'.symm))
      rw [map_smul, toMarked_mk, e, ← toMarked_mk, ← hcl, toMarked_mk, hΓ, markedMk, ← map_smul,
        Finsupp.smul_single_one]

end Published5.StringNet
