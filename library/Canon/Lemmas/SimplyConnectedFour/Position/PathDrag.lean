/-
A point of an open set of interior points dragged along a path.
-/
import Canon.Lemmas.DiscEmbedding.TranslationFlow
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.Manifold.InteriorChart
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Dragging a point along a path

For a path in an open set `O` of interior points of a manifold there is a smooth family of
diffeomorphisms, starting at the identity and fixed outside a compact subset of `O`, under which
the initial point moves along a path homotopic in `O` to the given one.  The path is cut into
pieces inside charts onto the model space and each piece is replaced by the translation along its
chord.

## Main definitions

* `Manifold.IsSupportedIn O Φ`: a family of diffeomorphisms supported in `O`.
* `Manifold.IsSupportedIn.track`: the path of a point under such a family.

## Main results

* `Manifold.exists_isSupportedIn_track_homotopic`: dragging along a path.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth family of diffeomorphisms which starts at the identity and moves only points of one
compact subset of `O`. -/
def IsSupportedIn (O : Set M) (Φ : ℝ → M ≃ₘ⟮I, I⟯ M) : Prop :=
  ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
    ∃ K, IsCompact K ∧ K ⊆ O ∧ ∀ t, ∀ x ∉ K, Φ t x = x

namespace IsSupportedIn

variable {O : Set M} {Φ Ψ : ℝ → M ≃ₘ⟮I, I⟯ M}

omit [FiniteDimensional ℝ E] in
/-- The constant family. -/
theorem refl (O : Set M) : IsSupportedIn O fun _ => Diffeomorph.refl I M ∞ :=
  ⟨contMDiff_snd, fun _ => rfl, ∅, isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩

omit [FiniteDimensional ℝ E] in
/-- Families compose stage by stage. -/
theorem comp (hΨ : IsSupportedIn O Ψ) (hΦ : IsSupportedIn O Φ) :
    IsSupportedIn O fun t => (Φ t).trans (Ψ t) := by
  obtain ⟨a₁, b₁, K₁, hK₁, hK₁O, e₁⟩ := hΦ
  obtain ⟨a₂, b₂, K₂, hK₂, hK₂O, e₂⟩ := hΨ
  refine ⟨a₂.comp (contMDiff_fst.prodMk a₁), fun x => ?_, K₁ ∪ K₂, hK₁.union hK₂,
    union_subset hK₁O hK₂O, fun t x hx => ?_⟩
  · show Ψ 0 (Φ 0 x) = x
    rw [b₁, b₂]
  · show Ψ t (Φ t x) = x
    rw [e₁ t x fun h => hx (Or.inl h), e₂ t x fun h => hx (Or.inr h)]

omit [FiniteDimensional ℝ E] in
/-- A point outside the set stays. -/
theorem eq_of_notMem (hΦ : IsSupportedIn O Φ) (t : ℝ) {x : M} (hx : x ∉ O) : Φ t x = x := by
  obtain ⟨-, -, K, -, hKO, h⟩ := hΦ
  exact h t x fun hK => hx (hKO hK)

omit [FiniteDimensional ℝ E] in
/-- A point of the set stays in it. -/
theorem mem (hΦ : IsSupportedIn O Φ) (t : ℝ) {x : M} (hx : x ∈ O) : Φ t x ∈ O := by
  by_contra h
  have e : Φ t x = x := (Φ t).injective (hΦ.eq_of_notMem t h)
  rw [e] at h
  exact h hx

/-- The path of a point. -/
def track (hΦ : IsSupportedIn O Φ) (x : O) :
    Path x ⟨Φ 1 x, hΦ.mem 1 x.2⟩ where
  toFun t := ⟨Φ t x, hΦ.mem t x.2⟩
  continuous_toFun := (hΦ.1.continuous.comp
    (continuous_subtype_val.prodMk continuous_const)).subtype_mk _
  source' := Subtype.ext (hΦ.2.1 x)
  target' := Subtype.ext (by simp)

end IsSupportedIn

variable [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- In a simply connected space paths with the same ends have homotopic images. -/
private theorem homotopic_of_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] (f : C(X, Y)) {x y : X} (p q : Path x y) {a b : Y}
    (P Q : Path a b) (hP : ∀ t, P t = f (p t)) (hQ : ∀ t, Q t = f (q t)) : P.Homotopic Q := by
  obtain ⟨F⟩ := (SimplyConnectedSpace.paths_homotopic p q).map f
  have ha : a = f x := by rw [← P.source, hP, p.source]
  have hb : b = f y := by rw [← P.target, hP, p.target]
  have eP : P = ((p.map f.continuous).cast ha hb) := Path.ext (funext hP)
  have eQ : Q = ((q.map f.continuous).cast ha hb) := Path.ext (funext hQ)
  rw [eP, eQ]
  exact ⟨F.pathCast ha hb⟩

omit [FiniteDimensional ℝ E] in
/-- Dragging along a path inside one chart onto the model space. -/
theorem exists_isSupportedIn_chart {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [IsManifold I ∞ M] {O : Set M} {q : V → M}
    (hq : IsLocalDiffeomorph 𝓘(ℝ, V) I ∞ q) (hinj : Function.Injective q) (hqO : range q ⊆ O)
    {a b : O} (γ : Path a b) (hγ : ∀ t, (γ t : M) ∈ range q) :
    ∃ Φ : ℝ → M ≃ₘ⟮I, I⟯ M, ∃ (hΦ : IsSupportedIn O Φ) (hb : Φ 1 a = b),
      ((hΦ.track a).cast rfl (Subtype.ext hb.symm)).Homotopic γ := by
  have hemb : IsOpenEmbedding q :=
    hq.isLocalHomeomorph.isOpenEmbedding_of_injective hinj
  obtain ⟨z, hz⟩ := γ.source ▸ hγ 0
  obtain ⟨z', hz'⟩ := γ.target ▸ hγ 1
  obtain ⟨C, Θ, hC, -, hΘ, h0, hadd, hfix, htr, -⟩ := DiscEmbedding.exists_translationFlow
    (w := fun _ => z' - z) contDiff_const (isCompact_singleton (x := z)) isOpen_univ
    (fun _ _ _ _ => mem_univ _) (fun _ _ _ _ => rfl)
  have hΘ' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ fun p : ℝ × V => Θ p.1 p.2 :=
    hΘ.comp_contMDiff (contMDiff_fst.prodMk_space contMDiff_snd)
  have hΘ'' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ fun p : ℝ × V => Θ (-p.1) p.2 :=
    (hΘ.comp (contDiff_fst.neg.prodMk contDiff_snd)).comp_contMDiff
      (contMDiff_fst.prodMk_space contMDiff_snd)
  have : Nonempty V := ⟨0⟩
  obtain ⟨Ξ, hΞ, hΞ0, hΞq, hΞfix⟩ := exists_diffeomorph_family_implant hinj hq hC hΘ' hΘ''
    (fun s x => by rw [← hadd, add_neg_cancel, h0]) (fun s x => by rw [← hadd, neg_add_cancel, h0])
    h0 hfix
  have hsupp : IsSupportedIn O Ξ :=
    ⟨hΞ, hΞ0, q '' C, hC.image hemb.continuous, (image_subset_range q C).trans hqO, hΞfix⟩
  have hb : Ξ 1 a = b := by
    rw [← hz, hΞq, htr z rfl 1 (right_mem_Icc.2 zero_le_one), one_smul, add_sub_cancel, hz']
  refine ⟨Ξ, hsupp, hb, ?_⟩
  -- both paths come from paths of the model space
  let g : C(V, O) := ⟨fun x => ⟨q x, hqO (mem_range_self x)⟩, hemb.continuous.subtype_mk _⟩
  let ψ : C(range q, V) := ⟨hemb.isEmbedding.toHomeomorph.symm,
    hemb.isEmbedding.toHomeomorph.symm.continuous⟩
  have hψ : ∀ x, ψ ⟨q x, mem_range_self x⟩ = x :=
    fun x => hemb.isEmbedding.toHomeomorph.symm_apply_apply x
  let c : Path z z' :=
    { toFun := fun t => ψ ⟨γ t, hγ t⟩
      continuous_toFun := ψ.continuous.comp
        ((continuous_subtype_val.comp γ.continuous).subtype_mk _)
      source' := by
        rw [← hψ z]
        exact congrArg ψ (Subtype.ext ((congrArg Subtype.val γ.source).trans hz.symm))
      target' := by
        rw [← hψ z']
        exact congrArg ψ (Subtype.ext ((congrArg Subtype.val γ.target).trans hz'.symm)) }
  refine homotopic_of_map g (Path.segment z z') c _ _ (fun t => Subtype.ext ?_)
    fun t => Subtype.ext ?_
  · show Ξ (t : ℝ) a = q (Path.segment z z' t)
    rw [← hz, hΞq, htr z rfl t t.2, Path.segment_apply, AffineMap.lineMap_apply_module']
    rw [add_comm]
  · show (γ t : M) = q (ψ ⟨γ t, hγ t⟩)
    exact (congrArg Subtype.val
      (hemb.isEmbedding.toHomeomorph.apply_symm_apply ⟨γ t, hγ t⟩)).symm

/-- **Dragging along a path.** -/
theorem exists_isSupportedIn_track_homotopic [IsManifold I ∞ M] {O : Set M} (hO : IsOpen O)
    (hint : ∀ x ∈ O, I.IsInteriorPoint x) {a b : O} (γ : Path a b) :
    ∃ Φ : ℝ → M ≃ₘ⟮I, I⟯ M, ∃ (hΦ : IsSupportedIn O Φ) (hb : Φ 1 a = b),
      ((hΦ.track a).cast rfl (Subtype.ext hb.symm)).Homotopic γ := by
  classical
  choose e hxe _ heO het hec hes _ using fun x : O =>
    exists_openPartialHomeomorph_of_isInteriorPoint (I := I) (toEuclidean : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))).symm
      (hint x x.2) (hO.mem_nhds x.2)
  have hmem : ∀ (x : O) z, z ∈ (e x).target := fun x z => by rw [het x]; exact mem_univ z
  have hq : ∀ x : O, IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞ (e x).symm := fun x z =>
    ⟨{ toPartialEquiv := (e x).symm.toPartialEquiv
       open_source := (e x).symm.open_source
       open_target := (e x).symm.open_target
       contMDiffOn_toFun := (hes x).contMDiffOn
       contMDiffOn_invFun := hec x }, hmem x z, fun _ _ => rfl⟩
  have hinj : ∀ x : O, Function.Injective (e x).symm := fun x z w h =>
    (e x).symm.injOn (hmem x z) (hmem x w) h
  have hrange : ∀ x : O, range (e x).symm = (e x).source := fun x => by
    rw [← image_univ, ← het x]
    exact (e x).symm.toPartialEquiv.image_source_eq_target
  have hope : ∀ x : O, IsOpen ((fun t => (γ t : M)) ⁻¹' (e x).source) := fun x =>
    (e x).open_source.preimage (continuous_subtype_val.comp γ.continuous)
  obtain ⟨t, ht0, htmono, ⟨n, hn⟩, htsub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    hope (fun s _ => mem_iUnion.2 ⟨γ s, hxe (γ s)⟩)
  -- the path up to a parameter
  have hext : ∀ (u v : unitInterval), ∃ p : Path (γ u) (γ v), ∀ s, p s = γ.extend ((Path.segment (u : ℝ) v) s) :=
    fun u v => ⟨((Path.segment (u : ℝ) v).map γ.continuous_extend).cast
      (γ.extend_extends' u).symm (γ.extend_extends' v).symm, fun s => rfl⟩
  choose sub hsub using hext
  suffices H : ∀ k, ∃ Φ : ℝ → M ≃ₘ⟮I, I⟯ M, ∃ (hΦ : IsSupportedIn O Φ)
      (hb : Φ 1 a = γ (t k)), ((hΦ.track a).cast rfl (Subtype.ext hb.symm)).Homotopic
        ((sub (t 0) (t k)).cast (by rw [ht0, γ.source]) rfl) by
    obtain ⟨Φ, hΦ, hb, hh⟩ := H n
    have hbn : γ (t n) = b := by rw [hn n le_rfl]; exact γ.target
    refine ⟨Φ, hΦ, hb.trans (congrArg Subtype.val hbn), ?_⟩
    have hh' := hh.pathCast (x₂ := a) (x₃ := b) rfl hbn.symm
    refine hh'.trans ?_
    let s0 : Path (0 : ℝ) 1 := ⟨⟨fun u => (u : ℝ), continuous_subtype_val⟩, rfl, rfl⟩
    refine homotopic_of_map ⟨γ.extend, γ.continuous_extend⟩ ((Path.segment (0 : ℝ) 1)) s0 _ _
      (fun s => ?_) fun s => (γ.extend_extends' s).symm
    show sub (t 0) (t n) s = _
    rw [hsub, ht0, hn n le_rfl]
    rfl
  intro k
  induction k with
  | zero =>
    refine ⟨_, IsSupportedIn.refl O, by rw [ht0, γ.source]; rfl, ?_⟩
    refine ⟨(Path.Homotopy.refl _).cast rfl (Path.ext (funext fun s => Subtype.ext ?_))⟩
    show (a : M) = sub (t 0) (t 0) s
    rw [hsub, ht0]
    simp
  | succ k ih =>
    obtain ⟨Φ, hΦ, hb, hh⟩ := ih
    obtain ⟨x, hx⟩ := htsub k
    obtain ⟨Ξ, hΞ, hc, hg⟩ := exists_isSupportedIn_chart (hq x) (hinj x)
      (hrange x ▸ heO x) (sub (t k) (t (k + 1))) fun s => by
        rw [hrange x]
        have hs : Path.segment ((t k : unitInterval) : ℝ) (t (k + 1)) s ∈ Icc ((t k : unitInterval) : ℝ) (t (k + 1)) :=
          by
            rw [← segment_eq_Icc ((Subtype.coe_le_coe.2 (htmono (Nat.le_succ k)))), ← Path.range_segment]
            exact mem_range_self s
        have hI : Path.segment ((t k : unitInterval) : ℝ) (t (k + 1)) s ∈ Icc (0 : ℝ) 1 :=
          ⟨(t k).2.1.trans hs.1, hs.2.trans (t (k + 1)).2.2⟩
        rw [hsub, γ.extend_apply hI]
        exact hx ⟨hs.1, hs.2⟩
    have hb' : Ξ 1 (Φ 1 a) = γ (t (k + 1)) := by rw [hb]; exact hc
    refine ⟨_, hΞ.comp hΦ, hb', ?_⟩
    -- the diagonal of a square
    let F : C(ℝ × ℝ, O) := ⟨fun p => ⟨Ξ p.2 (Φ p.1 a), hΞ.mem _ (hΦ.mem _ a.2)⟩,
      (hΞ.1.continuous.comp (continuous_snd.prodMk
        (hΦ.1.continuous.comp (continuous_fst.prodMk continuous_const)))).subtype_mk _⟩
    let bot : Path ((0 : ℝ), (0 : ℝ)) (1, 0) :=
      ⟨⟨fun s => ((s : ℝ), 0), by fun_prop⟩, rfl, rfl⟩
    let side : Path ((1 : ℝ), (0 : ℝ)) (1, 1) :=
      ⟨⟨fun s => (1, (s : ℝ)), by fun_prop⟩, rfl, rfl⟩
    let diag : Path ((0 : ℝ), (0 : ℝ)) (1, 1) :=
      ⟨⟨fun s => ((s : ℝ), (s : ℝ)), by fun_prop⟩, rfl, rfl⟩
    have h₁ : (((hΞ.comp hΦ).track a).cast rfl (Subtype.ext hb'.symm)).Homotopic
        (((hΦ.track a).cast rfl (Subtype.ext hb.symm)).trans
          ((hΞ.track (γ (t k))).cast rfl (Subtype.ext hc.symm))) := by
      refine homotopic_of_map F diag (bot.trans side) _ _ (fun s => Subtype.ext rfl) fun s => ?_
      rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · exact Subtype.ext (hΞ.2.1 _).symm
      · exact Subtype.ext (congrArg (Ξ _) hb.symm)
    refine h₁.trans ((hh.hcomp hg).trans ?_)
    refine homotopic_of_map ⟨γ.extend, γ.continuous_extend⟩
      ((Path.segment ((t 0 : unitInterval) : ℝ) (t k)).trans (Path.segment ((t k : unitInterval) : ℝ) (t (k + 1))))
      (Path.segment ((t 0 : unitInterval) : ℝ) (t (k + 1))) _ _ (fun s => ?_) fun s => hsub _ _ s
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs <;> exact hsub _ _ _

end Manifold
