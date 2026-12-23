/-
Identities and composites of conically smooth maps between basics.
-/
import Canon.Lemmas.Topology.Conical.Calculus
import Canon.Lemmas.Topology.Conical.Level

/-!
# Identities and composites

Conical smoothness between basics depends only on the values on the domain, passes to smaller
domains, is local, and holds of composites and identities. It also holds of the charts of a basic
off its cone-locus and of the changes of such coordinates.

## Main results

* `Topology.ConicalLevel.SmoothOn.congr`, `.mono`, `.of_local`, `.comp`.
* `Topology.smoothOn_id`: the identity of a basic is conically smooth.
* `Topology.isOpenEmbedding_coneChart`: the coordinates off the cone-locus are open embeddings.
-/

open Set Filter
open scoped NNReal

noncomputable section

namespace Topology

open ConicalLevel

theorem OpenCone.isOpenEmbedding_mk {X : Type*} [TopologicalSpace X] :
    IsOpenEmbedding fun p : Ioi (0 : ℝ≥0) × X => OpenCone.mk (p.1 : ℝ≥0) p.2 := by
  refine .of_continuous_injective_isOpenMap
    (OpenCone.continuous_mk.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd)) ?_ fun W hW => ?_
  · rintro ⟨⟨t, ht⟩, x⟩ ⟨⟨s, hs⟩, y⟩ h
    rcases OpenCone.mk_eq_mk_iff.1 h with ⟨rfl, rfl⟩ | ⟨h0, -⟩
    · rfl
    · exact absurd (show (0 : ℝ≥0) < t from ht) (h0 ▸ lt_irrefl t)
  · refine OpenCone.isOpen_iff.2 ?_
    have hval : IsOpenEmbedding fun p : Ioi (0 : ℝ≥0) × X => ((p.1 : ℝ≥0), p.2) :=
      isOpen_Ioi.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
    convert hval.isOpenMap W hW using 1
    ext ⟨t, x⟩
    constructor
    · rintro ⟨⟨⟨s, hs⟩, y⟩, hsy, h⟩
      rcases OpenCone.mk_eq_mk_iff.1 h with ⟨rfl, rfl⟩ | ⟨h0, -⟩
      · exact ⟨_, hsy, rfl⟩
      · exact absurd (show (0 : ℝ≥0) < s from hs) (h0 ▸ lt_irrefl s)
    · rintro ⟨⟨⟨s, hs⟩, y⟩, hsy, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨_, hsy, rfl⟩

namespace BasicChart

variable {S : StratifiedSpace.{0} → Type 1} {X : StratifiedSpace.{0}} {E : Type}

theorem snd_coneChart_ne_apex (φ : BasicChart S X)
    (x : (E × ℝ × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier) :
    (φ.coneChart E x).2 ≠ OpenCone.apex := fun h =>
  ((Real.toNNReal_pos.2 (Real.exp_pos x.1.2.1)).ne') (OpenCone.mk_eq_apex_iff.1 h)

theorem apex_notMem_range_coneChart (φ : BasicChart S X) (p : E) :
    (p, OpenCone.apex) ∉ range (φ.coneChart E) := fun ⟨x, hx⟩ =>
  φ.snd_coneChart_ne_apex x (congrArg Prod.snd hx)

end BasicChart

theorem isOpenEmbedding_coneChart {S : StratifiedSpace.{0} → Type 1} {X : StratifiedSpace.{0}}
    (φ : BasicChart S X) (hφ : IsOpenEmbedding φ.map) (E : Type) [TopologicalSpace E] :
    IsOpenEmbedding (φ.coneChart E) := by
  have hexp : IsOpenEmbedding fun x : ℝ =>
      (⟨Real.toNNReal (Real.exp x), Real.toNNReal_pos.2 (Real.exp_pos x)⟩ : Ioi (0 : ℝ≥0)) := by
    refine (Homeomorph.mk
      { toFun := fun x : ℝ => (⟨Real.toNNReal (Real.exp x),
          Real.toNNReal_pos.2 (Real.exp_pos x)⟩ : Ioi (0 : ℝ≥0))
        invFun := fun t => Real.log ((t : ℝ≥0) : ℝ)
        left_inv := fun x => by simp [Real.coe_toNNReal _ (Real.exp_pos x).le]
        right_inv := fun t => Subtype.ext <| by
          simp [Real.exp_log (NNReal.coe_pos.2 t.2)] } ?_ ?_).isOpenEmbedding
    · exact ((continuous_real_toNNReal.comp Real.continuous_exp).subtype_mk _)
    · exact (NNReal.continuous_coe.comp continuous_subtype_val).log fun t =>
        (NNReal.coe_pos.2 t.2).ne'
  let shuffle : (E × ℝ × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier ≃ₜ
      E × ℝ × (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) :=
    (Homeomorph.prodAssoc _ _ _).trans
      ((Homeomorph.refl E).prodCongr (Homeomorph.prodAssoc _ _ _))
  exact ((IsOpenEmbedding.id (X := E)).prodMap
    (OpenCone.isOpenEmbedding_mk.comp (hexp.prodMap hφ))).comp shuffle.isOpenEmbedding

theorem mem_range_coneChart {S : StratifiedSpace.{0} → Type 1} {X : StratifiedSpace.{0}}
    (φ : BasicChart S X) {E : Type} {p : E} {t : ℝ≥0} (ht : 0 < t) {x : X.carrier} :
    (p, OpenCone.mk t x) ∈ range (φ.coneChart E) ↔ x ∈ range φ.map := by
  constructor
  · rintro ⟨a, ha⟩
    rcases OpenCone.mk_eq_mk_iff.1 (congrArg Prod.snd ha) with ⟨-, h⟩ | ⟨-, h⟩
    · exact ⟨_, h⟩
    · exact absurd h ht.ne'
  · rintro ⟨⟨v, c⟩, rfl⟩
    refine ⟨((p, Real.log t, v), c), ?_⟩
    simp [BasicChart.coneChart, Real.exp_log (NNReal.coe_pos.2 ht)]

namespace ConicallySmoothStructure

variable {X : StratifiedSpace.{0}} (a : ConicallySmoothStructure X)

/-- The charts of a structure form a conically smooth atlas. -/
theorem isConicallySmoothAtlas_charts : IsConicallySmoothAtlas X a.charts :=
  isConicallySmoothAtlas_image a.2.isCZeroStratified a.2.hasRank a.2.maximal

theorem isOpenEmbedding_map {φ : BasicChart ConicallySmoothStructure X} (hφ : φ ∈ a.charts) :
    IsOpenEmbedding φ.map :=
  (a.isConicallySmoothAtlas_charts.2.1.1 φ hφ).2.2.1

theorem exists_mem_range_map (x : X.carrier) : ∃ φ ∈ a.charts, x ∈ range φ.map := by
  obtain ⟨_, ⟨φ, hφ, rfl⟩, hx, -⟩ :=
    a.isConicallySmoothAtlas_charts.2.1.2.1.exists_subset_of_mem_open (mem_univ x) isOpen_univ
  exact ⟨φ, hφ, hx⟩

theorem rank_lt_of_mem {φ : BasicChart ConicallySmoothStructure X} (hφ : φ ∈ a.charts) :
    φ.str.1 < a.1 :=
  conicallySmoothLevel.rank_link_lt a φ hφ

theorem height_lt_of_mem {φ : BasicChart ConicallySmoothStructure X} (hφ : φ ∈ a.charts) :
    φ.str.height < a.height :=
  Height.of_lt_of (a.rank_lt_of_mem hφ)

theorem transition {φ ψ : BasicChart ConicallySmoothStructure X} (hφ : φ ∈ a.charts)
    (hψ : ψ ∈ a.charts)
    (g : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
      EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) (h : ψ.map ∘ g = φ.map) :
    conicallySmoothLevel.IsSmoothOpenEmbedding φ.str ψ.str (EuclideanSpace ℝ (Fin φ.dim))
      (EuclideanSpace ℝ (Fin ψ.dim)) g :=
  a.isConicallySmoothAtlas_charts.2.1.2.2 φ hφ ψ hψ g h

end ConicallySmoothStructure

/-- A right inverse on the range of a map of a non-empty type. -/
abbrev coneCoordinates {X : StratifiedSpace.{0}} {E Y : Type} [Zero E]
    (φ : BasicChart ConicallySmoothStructure X) (g : Y → E × OpenCone X.carrier) :
    Y → (E × ℝ × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier :=
  have : Nonempty ((E × ℝ × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier) :=
    ⟨((0, 0, 0), OpenCone.apex)⟩
  Function.invFun (φ.coneChart E) ∘ g

theorem eqOn_coneCoordinates {X : StratifiedSpace.{0}} {E Y : Type} [Zero E]
    (φ : BasicChart ConicallySmoothStructure X) (g : Y → E × OpenCone X.carrier) :
    EqOn (φ.coneChart E ∘ coneCoordinates φ g) g (g ⁻¹' range (φ.coneChart E)) := fun x hx =>
  have : Nonempty ((E × ℝ × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier) :=
    ⟨((0, 0, 0), OpenCone.apex)⟩
  Function.invFun_eq hx

namespace ConicalLevel.SmoothOn

variable {Y Z Q : StratifiedSpace.{0}} {a : ConicallySmoothStructure Y}
  {b : ConicallySmoothStructure Z} {c : ConicallySmoothStructure Q}
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {U V : Set (E × OpenCone Y.carrier)} {g g' : E × OpenCone Y.carrier → F × OpenCone Z.carrier}

theorem continuousOn (h : conicallySmoothLevel.SmoothOn a b E F U g) : ContinuousOn g U := by
  rw [ConicalLevel.SmoothOn.eq_1] at h
  exact h.1

theorem congr (h : conicallySmoothLevel.SmoothOn a b E F U g) (he : EqOn g' g U) :
    conicallySmoothLevel.SmoothOn a b E F U g' := by
  induction hm : a.height + b.height using WellFoundedLT.induction generalizing Y Z a b E F with
  | _ m ih =>
  rw [ConicalLevel.SmoothOn.eq_1] at h ⊢
  obtain ⟨hc, hl, hs, ht⟩ := h
  refine ⟨hc.congr he, fun p hp hpe => ?_, fun ψ hψ => ?_, fun χ hχ k hk => ?_⟩
  · obtain ⟨W, hW, hpW, hA⟩ := hl p hp (he hp ▸ hpe)
    exact ⟨W, hW, hpW, fun k => (hA k).congr fun x hx => he hx.1⟩
  · exact ih _ (hm ▸ Height.add_lt_left (a.height_lt_of_mem hψ) _) (hs ψ hψ) (fun x hx => he hx) rfl
  · have hU : U ∩ g' ⁻¹' range (χ.coneChart F) = U ∩ g ⁻¹' range (χ.coneChart F) := by
      ext x
      exact and_congr_right fun hx => by rw [mem_preimage, mem_preimage, he hx]
    rw [hU] at hk ⊢
    exact ht χ hχ k fun x hx => (hk hx).trans (he hx.1)

theorem mono (h : conicallySmoothLevel.SmoothOn a b E F U g) (hVU : V ⊆ U) :
    conicallySmoothLevel.SmoothOn a b E F V g := by
  induction hm : a.height + b.height using WellFoundedLT.induction generalizing Y Z a b E F with
  | _ m ih =>
  rw [ConicalLevel.SmoothOn.eq_1] at h ⊢
  obtain ⟨hc, hl, hs, ht⟩ := h
  refine ⟨hc.mono hVU, fun p hp hpe => ?_, fun ψ hψ => ?_, fun χ hχ k hk => ?_⟩
  · obtain ⟨W, hW, hpW, hA⟩ := hl p (hVU hp) hpe
    exact ⟨W, hW, hpW, fun k => (hA k).mono (inter_subset_inter_left _ hVU)⟩
  · exact ih _ (hm ▸ Height.add_lt_left (a.height_lt_of_mem hψ) _) (hs ψ hψ) (preimage_mono hVU) rfl
  · have hχi := (isOpenEmbedding_coneChart χ (b.isOpenEmbedding_map hχ) F).injective
    have h' := ht χ hχ (coneCoordinates χ g) fun x hx => eqOn_coneCoordinates χ g hx.2
    refine (ih _ (hm ▸ Height.add_lt_right (b.height_lt_of_mem hχ) _) h'
      (inter_subset_inter_left _ hVU) rfl).congr fun x hx => ?_
    exact hχi ((hk hx).trans (eqOn_coneCoordinates χ g hx.2).symm)

theorem of_local (hc : ∀ x ∈ U, ∃ W, IsOpen W ∧ x ∈ W ∧
      conicallySmoothLevel.SmoothOn a b E F (U ∩ W) g) :
    conicallySmoothLevel.SmoothOn a b E F U g := by
  induction hm : a.height + b.height using WellFoundedLT.induction generalizing Y Z a b E F with
  | _ m ih =>
  rw [ConicalLevel.SmoothOn.eq_1]
  refine ⟨fun x hx => ?_, fun p hp hpe => ?_, fun ψ hψ => ?_, fun χ hχ k hk => ?_⟩
  · obtain ⟨W, hW, hxW, hA⟩ := hc x hx
    exact (continuousWithinAt_inter (hW.mem_nhds hxW)).1 (hA.continuousOn x ⟨hx, hxW⟩)
  · obtain ⟨W, hW, hpW, hA⟩ := hc _ hp
    rw [ConicalLevel.SmoothOn.eq_1] at hA
    obtain ⟨W', hW', hpW', hA'⟩ := hA.2.1 p ⟨hp, hpW⟩ hpe
    exact ⟨W ∩ W', hW.inter hW', ⟨hpW, hpW'⟩, fun k => (inter_assoc U W W') ▸ hA' k⟩
  · refine ih _ (hm ▸ Height.add_lt_left (a.height_lt_of_mem hψ) _) (fun x hx => ?_) rfl
    obtain ⟨W, hW, hxW, hA⟩ := hc _ hx
    rw [ConicalLevel.SmoothOn.eq_1] at hA
    exact ⟨ψ.coneChart E ⁻¹' W,
      hW.preimage (isOpenEmbedding_coneChart ψ (a.isOpenEmbedding_map hψ) E).continuous, hxW,
      hA.2.2.1 ψ hψ⟩
  · refine ih _ (hm ▸ Height.add_lt_right (b.height_lt_of_mem hχ) _) (fun x hx => ?_) rfl
    obtain ⟨W, hW, hxW, hA⟩ := hc x hx.1
    rw [ConicalLevel.SmoothOn.eq_1] at hA
    refine ⟨W, hW, hxW, ?_⟩
    rw [inter_right_comm]
    exact hA.2.2.2 χ hχ k fun y hy => hk ⟨hy.1.1, hy.2⟩

theorem comp {W : Set (F × OpenCone Z.carrier)} {h : F × OpenCone Z.carrier → G × OpenCone Q.carrier}
    (hh : conicallySmoothLevel.SmoothOn b c F G W h)
    (hg : conicallySmoothLevel.SmoothOn a b E F U g) (hUW : MapsTo g U W) :
    conicallySmoothLevel.SmoothOn a c E G U (h ∘ g) := by
  induction hm : a.height + b.height + c.height using WellFoundedLT.induction generalizing Y Z Q a b c E F G with
  | _ m ih =>
  have hgc := hg.continuousOn
  rw [ConicalLevel.SmoothOn.eq_1]
  refine ⟨hh.continuousOn.comp hgc hUW, fun p hp hpe => ?_, fun ψ hψ => ?_, fun χ hχ k hk => ?_⟩
  · by_cases hgp : (g (p, OpenCone.apex)).2 = OpenCone.apex
    · have hg' := hg
      have hh' := hh
      rw [ConicalLevel.SmoothOn.eq_1] at hg' hh'
      obtain ⟨A, hA, hpA, hgA⟩ := hg'.2.1 p hp hgp
      have hbase : g (p, OpenCone.apex) = ((g (p, OpenCone.apex)).1, OpenCone.apex) :=
        Prod.ext rfl hgp
      obtain ⟨B, hB, hpB, hhB⟩ := hh'.2.1 _ (hbase ▸ hUW hp) (hbase ▸ hpe)
      obtain ⟨B', hB', hBeq⟩ := continuousOn_iff'.1 hgc B hB
      refine ⟨A ∩ B', hA.inter hB', ⟨hpA, ?_⟩, fun k => ?_⟩
      · have h1 : (p, OpenCone.apex) ∈ g ⁻¹' B ∩ U :=
          ⟨by rw [mem_preimage, hbase]; exact hpB, hp⟩
        rw [hBeq] at h1
        exact h1.1
      · refine (hhB k).comp ((hgA k).mono (inter_subset_inter_right _ inter_subset_left))
          fun x hx => ⟨hUW hx.1, ?_⟩
        exact (hBeq.symm.subset ⟨hx.2.2, hx.1⟩).1
    · rcases OpenCone.eq_apex_or_eq_mk (g (p, OpenCone.apex)).2 with h0 | ⟨t, y, ht, hy⟩
      · exact absurd h0 hgp
      obtain ⟨χ, hχ, hyχ⟩ := b.exists_mem_range_map y
      have hmem : g (p, OpenCone.apex) ∈ range (χ.coneChart F) := by
        rw [show g (p, OpenCone.apex) = ((g (p, OpenCone.apex)).1, OpenCone.mk t y) from
          Prod.ext rfl hy]
        exact (mem_range_coneChart χ ht).2 hyχ
      have hg' := hg
      have hh' := hh
      rw [ConicalLevel.SmoothOn.eq_1] at hg' hh'
      have heq : EqOn (χ.coneChart F ∘ coneCoordinates χ g) g
          (U ∩ g ⁻¹' range (χ.coneChart F)) := fun x hx => eqOn_coneCoordinates χ g hx.2
      have hsm : conicallySmoothLevel.SmoothOn a c E G (U ∩ g ⁻¹' range (χ.coneChart F))
          (h ∘ g) :=
        (ih _ (hm ▸ Height.add_lt_left (Height.add_lt_right (b.height_lt_of_mem hχ) _) _)
          (hh'.2.2.1 χ hχ) (hg'.2.2.2 χ hχ _ heq) (fun x hx => by
            show χ.coneChart F (coneCoordinates χ g x) ∈ W
            rw [show χ.coneChart F (coneCoordinates χ g x) = g x from heq hx]
            exact hUW hx.1) rfl).congr fun x hx => congrArg h (heq hx).symm
      rw [ConicalLevel.SmoothOn.eq_1] at hsm
      obtain ⟨A, hA, hpA, hA'⟩ := hsm.2.1 p ⟨hp, hmem⟩ hpe
      obtain ⟨B, hB, hBeq⟩ := continuousOn_iff'.1 hgc _
        (isOpenEmbedding_coneChart χ (b.isOpenEmbedding_map hχ) F).isOpen_range
      refine ⟨A ∩ B, hA.inter hB, ⟨hpA, (hBeq.subset ⟨hmem, hp⟩).1⟩, fun k => (hA' k).mono ?_⟩
      exact fun x hx => ⟨⟨hx.1, (hBeq.symm.subset ⟨hx.2.2, hx.1⟩).1⟩, hx.2.1⟩
  · rw [ConicalLevel.SmoothOn.eq_1] at hg
    exact ih (ψ.str.height + b.height + c.height)
      (hm ▸ Height.add_lt_left (Height.add_lt_left (a.height_lt_of_mem hψ) _) _)
      (a := ψ.str) (b := b) (c := c) hh (hg.2.2.1 ψ hψ) (fun x hx => hUW hx) rfl
  · have hh' := hh
    rw [ConicalLevel.SmoothOn.eq_1] at hh'
    have h₁ := hh'.2.2.2 χ hχ (coneCoordinates χ h) fun x hx => eqOn_coneCoordinates χ h hx.2
    refine (ih _ (hm ▸ Height.add_lt_right (c.height_lt_of_mem hχ) _) h₁
      (hg.mono inter_subset_left) (fun x hx => ⟨hUW hx.1, hx.2⟩) rfl).congr fun x hx => ?_
    exact (isOpenEmbedding_coneChart χ (c.isOpenEmbedding_map hχ) G).injective
      ((hk hx).trans (eqOn_coneCoordinates χ h (show g x ∈ h ⁻¹' _ from hx.2)).symm)

/-- A map which takes no point of the domain on the cone-locus is conically smooth as soon as it
is so in every chart of the source off the cone-locus. -/
theorem of_source (hc : ContinuousOn g U) (hU : ∀ p, (p, OpenCone.apex) ∉ U)
    (hs : ∀ ψ ∈ a.charts, conicallySmoothLevel.SmoothOn ψ.str b
      (E × ℝ × EuclideanSpace ℝ (Fin ψ.dim)) F (ψ.coneChart E ⁻¹' U) (g ∘ ψ.coneChart E)) :
    conicallySmoothLevel.SmoothOn a b E F U g := by
  induction hm : b.1 using WellFoundedLT.induction generalizing Z b F U with
  | _ m ih =>
  rw [ConicalLevel.SmoothOn.eq_1]
  refine ⟨hc, fun p hp => absurd hp (hU p), hs, fun χ hχ k hk => ?_⟩
  have hemb := isOpenEmbedding_coneChart χ (b.isOpenEmbedding_map hχ) F
  refine ih _ (hm ▸ b.rank_lt_of_mem hχ) ?_ (fun p hp => hU p hp.1) (fun ψ hψ => ?_) rfl
  · refine hemb.toIsEmbedding.continuousOn_iff.2 ((hc.mono inter_subset_left).congr ?_)
    exact hk
  · have h := hs ψ hψ
    rw [ConicalLevel.SmoothOn.eq_1] at h
    exact h.2.2.2 χ hχ (k ∘ ψ.coneChart E) fun x hx => hk hx

/-- A map which takes no point into the cone-locus is conically smooth as soon as it is so in
every chart of the target off the cone-locus. -/
theorem of_target (hc : ContinuousOn g U) (hg : ∀ x ∈ U, (g x).2 ≠ OpenCone.apex)
    (ht : ∀ χ ∈ b.charts, ∃ k, EqOn (χ.coneChart F ∘ k) g (U ∩ g ⁻¹' range (χ.coneChart F)) ∧
      conicallySmoothLevel.SmoothOn a χ.str E (F × ℝ × EuclideanSpace ℝ (Fin χ.dim))
        (U ∩ g ⁻¹' range (χ.coneChart F)) k) :
    conicallySmoothLevel.SmoothOn a b E F U g := by
  induction hm : a.1 using WellFoundedLT.induction generalizing Y a E U with
  | _ m ih =>
  rw [ConicalLevel.SmoothOn.eq_1]
  refine ⟨hc, fun p hp hpe => absurd hpe (hg _ hp), fun ψ hψ => ?_, fun χ hχ k hk => ?_⟩
  · have hcont := (isOpenEmbedding_coneChart ψ (a.isOpenEmbedding_map hψ) E).continuous
    refine ih _ (hm ▸ a.rank_lt_of_mem hψ)
      (hc.comp hcont.continuousOn fun x hx => hx) (fun x hx => hg _ hx) (fun χ hχ => ?_) rfl
    obtain ⟨k, hk, hks⟩ := ht χ hχ
    rw [ConicalLevel.SmoothOn.eq_1] at hks
    exact ⟨k ∘ ψ.coneChart E, fun x hx => hk hx, hks.2.2.1 ψ hψ⟩
  · obtain ⟨k', hk', hks⟩ := ht χ hχ
    exact hks.congr fun x hx =>
      (isOpenEmbedding_coneChart χ (b.isOpenEmbedding_map hχ) F).injective
        ((hk hx).trans (hk' hx).symm)

/-- The product with the identity of a Euclidean factor. -/
theorem lift {E' F' M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] (ι : E' ≃L[ℝ] M × E)
    (κ : F' ≃L[ℝ] M × F) (h : conicallySmoothLevel.SmoothOn a b E F U g) :
    conicallySmoothLevel.SmoothOn a b E' F' {x | ((ι x.1).2, x.2) ∈ U}
      (ConicallyContDiffAlong.lift ι κ g) := by
  induction hm : a.height + b.height using WellFoundedLT.induction generalizing Y Z a b E F E' F' with
  | _ m ih =>
  have hmap : Continuous fun x : E' × OpenCone Y.carrier => ((ι x.1).2, x.2) :=
    (ι.continuous.comp continuous_fst).snd.prodMk continuous_snd
  have hcont : ContinuousOn (ConicallyContDiffAlong.lift ι κ g) {x | ((ι x.1).2, x.2) ∈ U} :=
    (ConicallyContDiffAlong.lift_contDiffAlong (k := 0) ι κ h.continuousOn)
  rw [ConicalLevel.SmoothOn.eq_1] at h ⊢
  obtain ⟨hc, hl, hs, ht⟩ := h
  refine ⟨hcont, fun p hp hpe => ?_, fun ψ hψ => ?_, fun χ hχ k hk => ?_⟩
  · obtain ⟨W, hW, hpW, hA⟩ := hl _ hp hpe
    exact ⟨{x | ((ι x.1).2, x.2) ∈ W}, hW.preimage hmap, hpW, fun k =>
      ConicallyContDiffAlong.lift_contDiffAlong ι κ (hA k)⟩
  · let ι' : (E' × ℝ × EuclideanSpace ℝ (Fin ψ.dim)) ≃L[ℝ]
        M × (E × ℝ × EuclideanSpace ℝ (Fin ψ.dim)) :=
      (ι.prodCongr (.refl ℝ (ℝ × EuclideanSpace ℝ (Fin ψ.dim)))).trans
        (ContinuousLinearEquiv.prodAssoc ℝ M E (ℝ × EuclideanSpace ℝ (Fin ψ.dim)))
    exact ih _ (hm ▸ Height.add_lt_left (a.height_lt_of_mem hψ) _) ι' κ (hs ψ hψ) rfl
  · let κ' : (F' × ℝ × EuclideanSpace ℝ (Fin χ.dim)) ≃L[ℝ]
        M × (F × ℝ × EuclideanSpace ℝ (Fin χ.dim)) :=
      (κ.prodCongr (.refl ℝ (ℝ × EuclideanSpace ℝ (Fin χ.dim)))).trans
        (ContinuousLinearEquiv.prodAssoc ℝ M F (ℝ × EuclideanSpace ℝ (Fin χ.dim)))
    have hrange : ∀ z : F' × OpenCone Z.carrier,
        z ∈ range (χ.coneChart F') ↔ ((κ z.1).2, z.2) ∈ range (χ.coneChart F) := fun z => by
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨(((κ w.1.1).2, w.1.2.1, w.1.2.2), w.2), rfl⟩
      · rintro ⟨w, hw⟩
        refine ⟨((z.1, w.1.2.1, w.1.2.2), w.2), Prod.ext rfl ?_⟩
        exact (congrArg Prod.snd hw :)
    have hdom : {x : E' × OpenCone Y.carrier | ((ι x.1).2, x.2) ∈ U} ∩
          ConicallyContDiffAlong.lift ι κ g ⁻¹' range (χ.coneChart F') =
        {x | ((ι x.1).2, x.2) ∈ U ∩ g ⁻¹' range (χ.coneChart F)} := by
      ext x
      refine and_congr_right fun _ => (hrange _).trans ?_
      simp [ConicallyContDiffAlong.lift]
    rw [hdom] at hk ⊢
    have hbig := ih _ (hm ▸ Height.add_lt_right (b.height_lt_of_mem hχ) _) ι κ'
      (ht χ hχ (coneCoordinates χ g) fun x hx => eqOn_coneCoordinates χ g hx.2) rfl
    refine hbig.congr fun x hx =>
      (isOpenEmbedding_coneChart χ (b.isOpenEmbedding_map hχ) F').injective ?_
    refine (hk hx).trans ?_
    have he := eqOn_coneCoordinates χ g (show ((ι x.1).2, x.2) ∈ g ⁻¹' _ from hx.2)
    simp only [Function.comp_apply] at he
    refine Prod.ext ?_ (congrArg Prod.snd he).symm
    show κ.symm ((ι x.1).1, (g ((ι x.1).2, x.2)).1) =
      κ.symm ((ι x.1).1, (coneCoordinates χ g ((ι x.1).2, x.2)).1.1)
    rw [show (coneCoordinates χ g ((ι x.1).2, x.2)).1.1 = (g ((ι x.1).2, x.2)).1 from
      congrArg Prod.fst he]

end ConicalLevel.SmoothOn

/-- The change of coordinates between two charts off the cone-locus is conically smooth. -/
theorem smoothOn_coneCoordinates {X : StratifiedSpace.{0}} (a : ConicallySmoothStructure X)
    {φ ψ : BasicChart ConicallySmoothStructure X} (hφ : φ ∈ a.charts) (hψ : ψ ∈ a.charts)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : (E × ℝ × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier →
      (E × ℝ × EuclideanSpace ℝ (Fin ψ.dim)) × OpenCone ψ.link.carrier)
    (U : Set ((E × ℝ × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier))
    (hk : EqOn (ψ.coneChart E ∘ k) (φ.coneChart E) U) :
    conicallySmoothLevel.SmoothOn φ.str ψ.str (E × ℝ × EuclideanSpace ℝ (Fin φ.dim))
      (E × ℝ × EuclideanSpace ℝ (Fin ψ.dim)) U k := by
  refine ConicalLevel.SmoothOn.of_local fun x hx => ?_
  have hψe := a.isOpenEmbedding_map hψ
  have hφe := a.isOpenEmbedding_map hφ
  have hmem : φ.map (x.1.2.2, x.2) ∈ range ψ.map := by
    have h := hk hx
    rcases OpenCone.mk_eq_mk_iff.1 (congrArg Prod.snd h) with ⟨-, h'⟩ | ⟨-, h'⟩
    · exact ⟨_, h'⟩
    · exact absurd h' (Real.toNNReal_pos.2 (Real.exp_pos _)).ne'
  obtain ⟨_, ⟨τ, hτ, rfl⟩, hxτ, hτsub⟩ :=
    a.isConicallySmoothAtlas_charts.2.1.2.1.exists_subset_of_mem_open
      (show φ.map (x.1.2.2, x.2) ∈ range φ.map ∩ range ψ.map from ⟨mem_range_self _, hmem⟩)
      (hφe.isOpen_range.inter hψe.isOpen_range)
  choose g₁ hg₁ using fun z => (hτsub (mem_range_self z) : τ.map z ∈ _).1
  choose g₂ hg₂ using fun z => (hτsub (mem_range_self z) : τ.map z ∈ _).2
  have h₁ := a.transition hτ hφ g₁ (funext hg₁)
  have h₂ := a.transition hτ hψ g₂ (funext hg₂)
  have : Nonempty (EuclideanSpace ℝ (Fin τ.dim) × OpenCone τ.link.carrier) :=
    ⟨(0, OpenCone.apex)⟩
  have hinv : Function.LeftInverse (Function.invFun g₁) g₁ :=
    Function.leftInverse_invFun h₁.1.injective
  have hT := ConicalLevel.SmoothOn.comp h₂.2.1 (h₁.2.2 _ hinv) (mapsTo_univ _ _)
  let ι : (E × ℝ × EuclideanSpace ℝ (Fin φ.dim)) ≃L[ℝ] (E × ℝ) × EuclideanSpace ℝ (Fin φ.dim) :=
    (ContinuousLinearEquiv.prodAssoc ℝ E ℝ _).symm
  let κ : (E × ℝ × EuclideanSpace ℝ (Fin ψ.dim)) ≃L[ℝ] (E × ℝ) × EuclideanSpace ℝ (Fin ψ.dim) :=
    (ContinuousLinearEquiv.prodAssoc ℝ E ℝ _).symm
  refine ⟨{y | ((ι y.1).2, y.2) ∈ range g₁}, h₁.1.isOpen_range.preimage
    ((ι.continuous.comp continuous_fst).snd.prodMk continuous_snd), ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hxτ
    exact ⟨z, hφe.injective ((hg₁ z).trans hz)⟩
  · refine ((hT.lift ι κ).mono inter_subset_right).congr fun y hy => ?_
    obtain ⟨z, hz⟩ := hy.2
    refine (isOpenEmbedding_coneChart ψ hψe E).injective ((hk hy.1).trans ?_)
    have hz' : (y.1.2.2, y.2) = g₁ z := hz.symm
    show φ.coneChart E y = ψ.coneChart E (((y.1.1, y.1.2.1,
      (g₂ (Function.invFun g₁ (y.1.2.2, y.2))).1)), (g₂ (Function.invFun g₁ (y.1.2.2, y.2))).2)
    simp only [BasicChart.coneChart, hz', hinv z, Prod.mk.eta, hg₁ z, hg₂ z]

/-- A chart of a basic off its cone-locus is conically smooth. -/
theorem smoothOn_coneChart {X : StratifiedSpace.{0}} (a : ConicallySmoothStructure X)
    {φ : BasicChart ConicallySmoothStructure X} (hφ : φ ∈ a.charts) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set ((E × ℝ × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier)) :
    conicallySmoothLevel.SmoothOn φ.str a (E × ℝ × EuclideanSpace ℝ (Fin φ.dim)) E U
      (φ.coneChart E) := by
  refine ConicalLevel.SmoothOn.of_target
    (isOpenEmbedding_coneChart φ (a.isOpenEmbedding_map hφ) E).continuous.continuousOn
    (fun x _ => φ.snd_coneChart_ne_apex x) fun χ hχ => ⟨coneCoordinates χ (φ.coneChart E), ?_, ?_⟩
  · exact fun x hx => eqOn_coneCoordinates χ _ hx.2
  · exact smoothOn_coneCoordinates a hφ hχ E _ _ fun x hx => eqOn_coneCoordinates χ _ hx.2

/-- The identity of a basic is conically smooth. -/
theorem smoothOn_id {X : StratifiedSpace.{0}} (a : ConicallySmoothStructure X) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Set (E × OpenCone X.carrier)) :
    conicallySmoothLevel.SmoothOn a a E E U id := by
  rw [ConicalLevel.SmoothOn.eq_1]
  refine ⟨continuousOn_id, fun p _ _ => ⟨univ, isOpen_univ, mem_univ _, fun k => .id⟩,
    fun ψ hψ => smoothOn_coneChart a hψ E _, fun χ hχ k hk => ?_⟩
  have hemb := isOpenEmbedding_coneChart χ (a.isOpenEmbedding_map hχ) E
  refine ConicalLevel.SmoothOn.of_source (hemb.toIsEmbedding.continuousOn_iff.2
    (continuousOn_id.congr hk)) (fun p hp => χ.apex_notMem_range_coneChart p hp.2)
    fun ψ hψ => smoothOn_coneCoordinates a hψ hχ E _ _ fun x hx => hk hx

end Topology
