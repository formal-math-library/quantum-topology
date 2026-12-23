/-
Families of open embeddings and moves.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Solves
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Families of open embeddings and moves

A conically smooth family keeps cone-loci, so the stratum of the image of a point does not depend
on the parameter. So a move which is the identity at one parameter is a family of open
embeddings.  Two families of open embeddings give the partial family which takes the one to
the other.

## Main definitions

* `Topology.IsOpenEmbeddingFamily.transition`: the partial family from one family to another.

## Main results

* `Topology.IsConicallySmoothFamilyOn.eventually_strat_eq`, `.strat_eq`.
* `Topology.IsOpenEmbeddingFamily.of_locally`: families agreeing locally with families.
* `Topology.PartialFamily.IsMove.isOpenEmbeddingFamily`.
-/

open Set Filter

noncomputable section

namespace Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : ConicallySmoothStratifiedSpace}

/-- The stratum of the image of a point is locally constant in the parameter. -/
theorem IsConicallySmoothFamilyOn.eventually_strat_eq {S : Set (E × X.carrier)}
    {f : E × X.carrier → Y.carrier} (hf : IsConicallySmoothFamilyOn E S f) (hS : IsOpen S)
    (hfc : ContinuousOn f S) {z : E × X.carrier} (hz : z ∈ S) :
    ∀ᶠ e in 𝓝 z.1, Y.toStratifiedSpace.strat (f (e, z.2)) = Y.toStratifiedSpace.strat (f z) := by
  obtain ⟨e₀, x⟩ := z
  obtain ⟨φ, hφ, p, rfl⟩ := X.str.exists_locus_chart x
  obtain ⟨ψ, hψ, q, hq⟩ := Y.str.exists_locus_chart (f (e₀, φ.map (p, OpenCone.apex)))
  have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) :=
    ⟨(q, OpenCone.apex)⟩
  set U := φ.prodMap E ⁻¹' (S ∩ f ⁻¹' range ψ.map)
  have hU : IsOpen U :=
    (hfc.isOpen_inter_preimage hS (Y.str.isOpenEmbedding_map hψ).isOpen_range).preimage
      (continuous_prodMap hφ)
  set g := Function.invFun ψ.map ∘ f ∘ φ.prodMap E
  have hg : EqOn (ψ.map ∘ g) (f ∘ φ.prodMap E) U := fun y hy => Function.invFun_eq hy.2
  have h₀ : ((e₀, p), OpenCone.apex) ∈ U := ⟨hz, _, hq⟩
  have hs := hf φ hφ ψ hψ g hg
  rw [ConicalLevel.SmoothOn.eq_1] at hs
  obtain ⟨W, hW, hpW, hA⟩ := hs.2.1 (e₀, p) h₀
    (congrArg Prod.snd ((Y.str.isOpenEmbedding_map hψ).injective ((hg h₀).trans hq.symm)))
  obtain ⟨-, hlocus, -⟩ := hA 1
  obtain ⟨-, F, hF, -⟩ := Y.str.isStratifiedOpenEmbedding_map hψ
  have hc : Continuous fun e : E =>
      (((e, p), OpenCone.apex) :
        (E × EuclideanSpace ℝ (Fin φ.dim)) × OpenCone φ.link.carrier) := by fun_prop
  filter_upwards [((hU.inter hW).preimage hc).mem_nhds ⟨h₀, hpW⟩] with e he
  show Y.toStratifiedSpace.strat ((f ∘ φ.prodMap E) ((e, p), OpenCone.apex)) = _
  rw [← hg he.1, ← hq, Function.comp_apply, ← hF]
  refine (F.comm _).trans ((congrArg F.base ?_).trans (F.comm _).symm)
  exact congrArg ψ.link.openConeStrat (hlocus (e, p) he)

/-- The stratum of the image of a point does not depend on the parameter. -/
theorem IsConicallySmoothFamilyOn.strat_eq {f : E × X.carrier → Y.carrier}
    (hf : IsConicallySmoothFamilyOn E univ f) (hfc : Continuous f) (e e' : E) (x : X.carrier) :
    Y.toStratifiedSpace.strat (f (e, x)) = Y.toStratifiedSpace.strat (f (e', x)) :=
  IsLocallyConstant.apply_eq_of_preconnectedSpace
    ((IsLocallyConstant.iff_eventually_eq fun e => Y.toStratifiedSpace.strat (f (e, x))).2
      fun e => hf.eventually_strat_eq isOpen_univ hfc.continuousOn (z := (e, x)) trivial) e e'

theorem IsOpenEmbeddingFamily.continuous {f : E × X.carrier → Y.carrier}
    (hf : IsOpenEmbeddingFamily E f) : Continuous f :=
  continuous_snd.comp hf.1.continuous

/-- A map which near each two points agrees with one family of open embeddings is a family of
open embeddings. -/
theorem IsOpenEmbeddingFamily.of_locally {f : E × X.carrier → Y.carrier}
    (h : ∀ z z', ∃ g, IsOpenEmbeddingFamily E g ∧ (∀ᶠ w in 𝓝 z, f w = g w) ∧
      ∀ᶠ w in 𝓝 z', f w = g w) :
    IsOpenEmbeddingFamily E f := by
  have hloc : ∀ z, ∃ g O, IsOpenEmbeddingFamily E g ∧ IsOpen O ∧ z ∈ O ∧ EqOn f g O := fun z => by
    obtain ⟨g, hg, hev, -⟩ := h z z
    obtain ⟨O, hO, hO', hzO⟩ := eventually_nhds_iff.1 hev
    exact ⟨g, O, hg, hO', hzO, hO⟩
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun z => by
    obtain ⟨g, hg, hev, -⟩ := h z z
    exact hg.continuous.continuousAt.congr (hev.mono fun w hw => hw.symm)
  have hfs : IsConicallySmoothFamilyOn E univ f := .of_local fun z _ => by
    obtain ⟨g, O, hg, hO, hzO, heq⟩ := hloc z
    exact ⟨O, hO, hzO, (hg.2.2.1.mono (subset_univ _)).congr fun w hw => heq hw.2⟩
  have hinj : Function.Injective fun z => (z.1, f z) := fun z z' hzz => by
    obtain ⟨g, hg, hz, hz'⟩ := h z z'
    refine hg.1.injective ?_
    show (z.1, g z) = (z'.1, g z')
    rw [← hz.self_of_nhds, ← hz'.self_of_nhds]
    exact hzz
  have hemb : IsOpenEmbedding fun z => (z.1, f z) := by
    refine .of_continuous_injective_isOpenMap (continuous_fst.prodMk hfc) hinj fun W hW => ?_
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨g, O, hg, hO, hzO, heq⟩ := hloc z
    have hsub : (fun z => (z.1, g z)) '' (W ∩ O) ⊆ (fun z => (z.1, f z)) '' W := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨w, hw.1, Prod.ext rfl (heq hw.2)⟩
    refine mem_of_superset ?_ hsub
    show (fun z => (z.1, g z)) '' (W ∩ O) ∈ 𝓝 (z.1, f z)
    rw [heq hzO]
    exact (hg.1.isOpenMap _ (hW.inter hO)).mem_nhds ⟨z, ⟨hz, hzO⟩, rfl⟩
  refine Supplements.isOpenEmbeddingFamily_iff.2
    ⟨hemb, fun w w' hw => ?_, hfs, fun k hk => .of_local ?_⟩
  · obtain ⟨g, hg, hwg, hwg'⟩ := h w w'
    rw [hwg.self_of_nhds, hwg'.self_of_nhds]
    exact (Supplements.isOpenEmbeddingFamily_iff.1 hg).2.1 w w' hw
  · rintro _ ⟨z, rfl⟩
    obtain ⟨g, O, hg, hO, hzO, heq⟩ := hloc z
    obtain ⟨l, hl⟩ := exists_inverse hg.1 fun _ => z.2
    refine ⟨(fun z => (z.1, g z)) '' O, hg.1.isOpenMap _ hO,
      ⟨z, hzO, Prod.ext rfl (heq hzO).symm⟩,
      ((hg.2.2.2 l hl).mono fun w hw => image_subset_range _ O hw.2).congr ?_⟩
    rintro _ ⟨-, w, hw, rfl⟩
    show k (w.1, g w) = l (w.1, g w)
    rw [hl, ← heq hw, hk]

/-- A move which is the identity at one parameter is a family of open embeddings. -/
theorem PartialFamily.IsMove.isOpenEmbeddingFamily {Ψ : PartialFamily E Y} (h : Ψ.IsMove)
    (h₀ : ∀ y, Ψ.fn (0, y) = y) : IsOpenEmbeddingFamily E Ψ.fn := by
  have hs : IsConicallySmoothFamilyOn E univ Ψ.fn := h.1 ▸ Ψ.smooth
  refine Supplements.isOpenEmbeddingFamily_iff.2
    ⟨.of_continuous_injective_isOpenMap (continuous_fst.prodMk h.continuous_fn)
      (fun z z' hzz => ?_) fun W hW => ?_,
    fun w w' _ => ?_, hs,
    fun k hk => ((h.symm.1 ▸ Ψ.symm.smooth :
      IsConicallySmoothFamilyOn E univ Ψ.symm.fn).mono (subset_univ _)).congr ?_⟩
  · obtain ⟨t, y⟩ := z
    obtain ⟨t', y'⟩ := z'
    obtain ⟨ht, hy⟩ := Prod.mk.inj hzz
    simp only at ht hy
    subst ht
    exact Prod.ext rfl (Ψ.eq_of_fn_eq (h.mem_source _) (h.mem_source _) hy)
  · rw [image_congr fun z _ => (Ψ.apply_eq (h.mem_source z)).symm]
    exact Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source hW fun z _ => h.mem_source z
  · rw [hs.strat_eq h.continuous_fn w.1 0 w.2, hs.strat_eq h.continuous_fn w'.1 0 w'.2, h₀, h₀]
  · rintro _ ⟨z, rfl⟩
    show k (z.1, Ψ.fn z) = Ψ.symm.fn (z.1, Ψ.fn z)
    rw [hk, h.symm_fn_fn]

section Transition

variable {a b : E × X.carrier → Y.carrier}

/-- The value of the map from the image of one family to that of the other. -/
private theorem extend_mk_apply (ha : IsOpenEmbeddingFamily E a) (z : E × X.carrier) :
    Function.extend (fun w => (w.1, a w)) (fun w => (w.1, b w)) id (z.1, a z) = (z.1, b z) :=
  ha.1.injective.extend_apply _ _ z

private theorem continuousOn_extend_mk (ha : IsOpenEmbeddingFamily E a)
    (hb : IsOpenEmbeddingFamily E b) :
    ContinuousOn (Function.extend (fun w => (w.1, a w)) (fun w => (w.1, b w)) id)
      (range fun w => (w.1, a w)) := by
  rintro _ ⟨z, rfl⟩
  refine ContinuousAt.continuousWithinAt ?_
  rw [← ha.1.continuousAt_iff]
  exact hb.1.continuous.continuousAt.congr (Eventually.of_forall fun w =>
    (extend_mk_apply ha w).symm)

private theorem smoothOn_extend_mk (ha : IsOpenEmbeddingFamily E a)
    (hb : IsOpenEmbeddingFamily E b) :
    IsConicallySmoothFamilyOn E (range fun w => (w.1, a w))
      fun z => (Function.extend (fun w => (w.1, a w)) (fun w => (w.1, b w)) id z).2 := by
  refine .of_local ?_
  rintro _ ⟨z, rfl⟩
  obtain ⟨k, hk⟩ := exists_inverse ha.1 fun _ => z.2
  refine ⟨univ, isOpen_univ, trivial, ((hb.2.2.1.comp (ha.2.2.2 k hk)
    (continuousOn_inverse ha.1 hk) fun _ _ => trivial).mono inter_subset_left).congr ?_⟩
  rintro _ ⟨⟨w, rfl⟩, -⟩
  show (Function.extend (fun w => (w.1, a w)) (fun w => (w.1, b w)) id (w.1, a w)).2 =
    b (w.1, k (w.1, a w))
  rw [extend_mk_apply ha, hk]

/-- The partial family on the image of `a` which takes `a` to `b`. -/
def IsOpenEmbeddingFamily.transition (ha : IsOpenEmbeddingFamily E a)
    (hb : IsOpenEmbeddingFamily E b) : PartialFamily E Y where
  toFun := Function.extend (fun w => (w.1, a w)) (fun w => (w.1, b w)) id
  invFun := Function.extend (fun w => (w.1, b w)) (fun w => (w.1, a w)) id
  source := range fun w => (w.1, a w)
  target := range fun w => (w.1, b w)
  map_source' := by
    rintro _ ⟨z, rfl⟩
    exact ⟨z, (extend_mk_apply ha z).symm⟩
  map_target' := by
    rintro _ ⟨z, rfl⟩
    exact ⟨z, (extend_mk_apply hb z).symm⟩
  left_inv' := by
    rintro _ ⟨z, rfl⟩
    simp only
    rw [extend_mk_apply ha, extend_mk_apply hb]
  right_inv' := by
    rintro _ ⟨z, rfl⟩
    simp only
    rw [extend_mk_apply hb, extend_mk_apply ha]
  open_source := ha.1.isOpen_range
  open_target := hb.1.isOpen_range
  continuousOn_toFun := continuousOn_extend_mk ha hb
  continuousOn_invFun := continuousOn_extend_mk hb ha
  fst_apply' := by
    rintro _ ⟨z, rfl⟩
    simp only
    rw [extend_mk_apply ha]
  smooth' := smoothOn_extend_mk ha hb
  smooth_symm' := smoothOn_extend_mk hb ha

@[simp] theorem IsOpenEmbeddingFamily.transition_source (ha : IsOpenEmbeddingFamily E a)
    (hb : IsOpenEmbeddingFamily E b) :
    (ha.transition hb).source = range fun w => (w.1, a w) := rfl

theorem IsOpenEmbeddingFamily.transition_fn (ha : IsOpenEmbeddingFamily E a)
    (hb : IsOpenEmbeddingFamily E b) (z : E × X.carrier) :
    (ha.transition hb).fn (z.1, a z) = b z :=
  congrArg Prod.snd (extend_mk_apply ha z)

end Transition

end Topology
