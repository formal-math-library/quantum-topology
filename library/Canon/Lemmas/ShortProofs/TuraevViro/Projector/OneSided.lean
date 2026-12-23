/-
A loop at a vertex of one end alone against the map.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.DiscMaps
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.FanEntries
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StarClass

/-!
# A loop at a vertex of one end alone

At a vertex of the first surface off the second, or of the second off the first, the link is a
disc inside the fan.  The map after, or before, a loop there is the dimension of the loop times
the map.

## Main results

* `map_comp_loopOperator_of_source`: a vertex of the first surface alone.
* `loopOperator_comp_map_of_target`: a vertex of the second surface alone.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex Function StringNet
open _root_.TuraevViro (DiscClosure RelativeComplex discTransport)
open _root_.TuraevViro.Excision (insertAt extractAt)
open _root_.TuraevViro.RelativeComplex (LabelledState mapEdge mapTriangle)
open ShortProofs.TuraevViroRelative (StateIndex stateIndex)
open scoped Classical TensorProduct

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The first ends of the sides along a fan are without repetition. -/
theorem nodup_map_fst_fanSides {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
    {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} (S : DiscClosure K P v) {U : Type} {f : Fin n → U}
    (hf : Function.Injective f) (d : K.Dart) :
    ((fanSides S f d (minimalPeriod (⇑S.rot) d)).map Prod.fst).Nodup := by
  rw [fanSides, List.map_map]
  exact List.nodup_range.map_on fun a ha b hb => eq_of_fanSide_fst_eq S f hf d
    (List.mem_range.1 ha) (List.mem_range.1 hb)

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] in
/-- A multiple of an identification of discs, followed by another. -/
theorem smul_discTransport_comp {ι : Type} {a b c : ι → C} (hbc : ∀ j, b j = c j)
    (hac : ∀ j, a j = c j) {h : ∀ j, a j = b j}
    {N : (⨂[k] j : ι, (𝟙_ C ⟶ a j)) →ₗ[k] ⨂[k] j : ι, (𝟙_ C ⟶ b j)} (w e : k)
    (he : N = e • discTransport k h) :
    w • (discTransport k hbc ∘ₗ N) = (w * e) • discTransport k hac := by
  rw [he, LinearMap.comp_smul, TuraevViro.discTransport_comp, smul_smul]

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C] in
/-- A multiple of an identification of discs, after another. -/
theorem smul_comp_discTransport {ι : Type} {a b c : ι → C} (hab : ∀ j, a j = b j)
    (hac : ∀ j, a j = c j) {h : ∀ j, b j = c j}
    {N : (⨂[k] j : ι, (𝟙_ C ⟶ b j)) →ₗ[k] ⨂[k] j : ι, (𝟙_ C ⟶ c j)} (w e : k)
    (he : N = e • discTransport k h) :
    w • (N ∘ₗ discTransport k hab) = (w * e) • discTransport k hac := by
  rw [he, LinearMap.smul_comp, TuraevViro.discTransport_comp, smul_smul]

variable {n n' m : ℕ} {ι : Type} [Fintype ι] {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v}
  {S' : DiscClosure K' P' v'} {L : PreAbstractSimplicialComplex (Fin m)}
  {Q : Set (Fin 4 → Fin m)} (W : RelativeComplex S S' L Q) (Y : ι → Center C)
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) (κ : C) [Fintype (SimpleClass C)]

omit [Fintype ι] in
/-- **The entry of a loop at a vertex of no disc** is a scalar on the identification of the
discs. -/
theorem extractAt_loop_insertAt_of_off {q : Fin n}
    (hdisc : ∀ d j, d.1.1 = q → S.face d ≠ Sum.inr j) {f : Fin n → Fin m} (hf : StrictMono f)
    (hA : ∀ s ∈ K.faces, s.image f ∈ L.faces) {p : Fin m} (hp : f q = p) {a b : Fin m}
    {γ : Route (Fin m) a b} (hfan : IsFanRoute S f q γ) {x₀ : LabelledState k C L}
    {corners : Finset (Fin m) → Fin 3 → Fin m} {R : Finset (Finset (Fin m))}
    (hR : ∀ t ∈ R, Function.Injective ![p, corners t 0, corners t 1, corners t 2])
    {y y₂ : LabelledState k C K}
    {g g₂ : (Fin m → SimpleClass C) × (Sym2 (Fin m) → StateIndex k C)}
    (hy : ReadsEnd k p f x₀ y g) (hy₂ : ReadsEnd k p f x₀ y₂ g₂) {A : Finset (Fin m)}
    (hAγ : A = γ.verts.toFinset) :
    ∃ h, extractAt k S Y y₂ ∘ₗ
        loopOperator k S.toMap S.orientation S.base (S.colours Y) ⟨r.1, r.2.1⟩ (loopAt q κ) ∘ₗ
        insertAt k S Y y =
      ((∏ u ∈ A, r.1 (g.1 u) * r.1 (g₂.1 u)) *
        ∑ s : ∀ u : A, StarIdx k p κ u (g.1 u) (g₂.1 u), ∏ d ∈ γ.darts.toFinset,
          (starConjugation k p κ (readLabels k x₀) (readStates k x₀) corners R hR).dartCoeff
            g g₂ s d) •
        discTransport k (a := S.discSides Y y.1) (b := S.discSides Y y₂.1) h := by
  have hoff : EqOffStar k q y y₂ :=
    (hy.eqOffStar hf hA hp).symm.trans (hy₂.eqOffStar hf hA hp)
  obtain ⟨Φ, he, hΦ⟩ := exists_fanEntries (hp := hp) S hf κ Y hy hy₂ ⟨r.1, r.2.1⟩
    (A := A) (fun u => by rw [hAγ, List.mem_toFinset, hfan.mem_verts_iff])
    (DD := γ.darts.toFinset) (fun u w => by rw [List.mem_toFinset, hfan.mem_darts_iff]) hR
  refine ⟨discSides_eq_of_eqOffStar k S Y q hdisc hoff, he.trans ?_⟩
  rw [mul_smul, Finset.sum_smul]
  refine congrArg _ (Finset.sum_congr rfl fun s _ => congrArg _ ?_)
  obtain ⟨β, γ', hs, hβ, -⟩ := hΦ s
  rw [hs]
  refine map_dressedFace_of_forall_ne k Y S (fun d j hd e => hdisc d j e hd) (fun d j hd => ?_)
    hβ (discSides_eq_of_eqOffStar k S Y q hdisc hoff)
  have h1 : q ≠ d.1.1 := fun e => hdisc d j e.symm hd
  have h2 : q ≠ d.1.2 := fun e => hdisc _ j ((next_dart_fst S d).trans e.symm)
    (((S.face_eq_iff d _).2 ⟨1, by rw [zpow_one]⟩).symm.trans hd)
  refine (hoff.1 _ ?_ ?_).symm <;> by_cases hlt : d.1.1 < d.1.2 <;>
    simp [Dart.edge, Dart.swap, hlt, h1, h2]

omit [Fintype ι] in
/-- The classes of states that meet a given one of the first surface, with a loop there. -/
theorem sum_class_of_source {q : Fin n} (hq : W.source q ∉ Set.range W.target)
    {corners : Finset (Fin m) → Fin 3 → Fin m} {R : Finset (Finset (Fin m))}
    (hpos : ∀ t ∈ R, ![W.source q, corners t 0, corners t 1, corners t 2] ∈ Q)
    (hinj : Set.InjOn (fun t => Finset.univ.image (corners t)) R)
    (hall : ∀ x y z, ![W.source q, x, y, z] ∈ Q →
      ∃ t ∈ R, Finset.univ.image (corners t) = {x, y, z})
    {a u : Fin m} {γ₀ : Route (Fin m) u a} (hnd : γ₀.verts.Nodup)
    (hfan : IsFanRoute S W.source q (Route.cons a γ₀))
    (hlink : IsDiscLink corners R (Route.cons a γ₀) (Route.nil a))
    [Fintype (LabelledState k C L)] {x₀ : LabelledState k C L} {x' : LabelledState k C K'}
    {y : LabelledState k C K}
    (ht : x₀.restrict W.target W.target_strictMono W.image_target_mem k = x')
    (hy : EqOffStar k q (x₀.restrict W.source W.source_strictMono W.image_source_mem k) y) :
    ∑ z ∈ Finset.univ.filter (EqOffStar k (W.source q) x₀),
        (if h : z.restrict W.target W.target_strictMono W.image_target_mem k = x' then
          W.stateWeight k ⟨r.1, r.2.1⟩ D z •
            (discTransport k (fun j => (W.discSides_eq Y z.1 j).trans
              (S'.discSides_congr Y (congrArg Sigma.fst h) j)) ∘ₗ
              extractAt k S Y (z.restrict W.source W.source_strictMono W.image_source_mem k) ∘ₗ
              loopOperator k S.toMap S.orientation S.base (S.colours Y) ⟨r.1, r.2.1⟩ (loopAt q κ) ∘ₗ
              insertAt k S Y y)
        else 0) =
      ∑ z ∈ Finset.univ.filter (EqOffStar k (W.source q) x₀),
        PivotalCategoryB.scalarDim k κ •
          (if h : z.restrict W.target W.target_strictMono W.image_target_mem k = x' then
            W.stateWeight k ⟨r.1, r.2.1⟩ D z •
              (discTransport k (fun j => (W.discSides_eq Y z.1 j).trans
                (S'.discSides_congr Y (congrArg Sigma.fst h) j)) ∘ₗ
                extractAt k S Y (z.restrict W.source W.source_strictMono W.image_source_mem k) ∘ₗ
                insertAt k S Y y)
          else 0) := by
  set p := W.source q with hpdef
  have hdisc : ∀ d j, d.1.1 = q → S.face d ≠ Sum.inr j := fun d j hd hdf => by
    obtain ⟨δ', -, h1, -⟩ := exists_disc_target W hdf
    exact hq ⟨_, h1.trans (congrArg W.source hd)⟩
  have hR : ∀ t ∈ R, Function.Injective ![p, corners t 0, corners t 1, corners t 2] := fun t ht =>
    (W.isOrientation.1 _ (hpos t ht)).1
  set A := γ₀.verts.toFinset with hA
  have hAγ : A = (Route.cons a γ₀).verts.toFinset := by
    simp [hA, Route.verts, Finset.insert_eq_of_mem (List.mem_toFinset.2 γ₀.last_mem)]
  have hsA : ∀ u', s(p, u') ∈ Set.range (fun e : K.OrdEdge =>
      s(W.source e.1.1, W.source e.1.2)) ↔ u' ∈ A := fun u' => by
    rw [hpdef, mem_range_edgePair_iff W.source_strictMono.injective, hAγ, List.mem_toFinset,
      hfan.mem_verts_iff]
  have hsB : ∀ u', s(p, u') ∈ Set.range (fun e : K'.OrdEdge =>
      s(W.target e.1.1, W.target e.1.2)) ↔ u' ∈ (∅ : Finset (Fin m)) := fun u' =>
    iff_of_false (not_mem_range_edgePair hq) (Finset.notMem_empty _)
  have htgt : ∀ z, EqOffStar k p x₀ z →
      z.restrict W.target W.target_strictMono W.image_target_mem k =
        x₀.restrict W.target W.target_strictMono W.image_target_mem k := fun z hz =>
    hz.restrict_eq W.target_strictMono W.image_target_mem hq
  obtain ⟨gy, hgy⟩ := exists_readsEnd W.source_strictMono W.image_source_mem rfl hy
  obtain ⟨x, hx⟩ :=
    hgy.exists_lab (hR := hR) W.source_strictMono rfl hfan
  have hh : ∀ j, S.discSides Y y.1 j = S'.discSides Y x'.1 j := fun j =>
    ((discSides_eq_of_eqOffStar k S Y q hdisc hy j).symm.trans (W.discSides_eq Y x₀.1 j)).trans
      (S'.discSides_congr Y (congrArg Sigma.fst ht) j)
  have hV := mem_scopeVerts_iff k (readLabels k x₀) (readStates k x₀) hR W.isOrientation
    W.isManifold hpos hall hlink
  have hE := mem_scopeEdges_iff k (readLabels k x₀) (readStates k x₀) hR W.isOrientation
    W.isManifold hpos hall hlink
  let g₀ : (Fin m → SimpleClass C) × (Sym2 (Fin m) → StateIndex k C) :=
    (fun _ => SimpleClass.unit k C, fun _ => Classical.arbitrary _)
  let G := starConjugation k p κ (readLabels k x₀) (readStates k x₀) corners R hR
  let wt : (Fin m → SimpleClass C) × (Sym2 (Fin m) → StateIndex k C) → k := fun g =>
    (∏ t ∈ R, (linkOf k p x₀ hR).weight t g) *
      ∏ u' ∈ (linkOf k p x₀ hR).scopeVerts (Route.cons a γ₀) R,
        starEdgeFactor p W ⟨r.1, r.2.1⟩ u' (g.1 u')
  let off := offWeight p W ⟨r.1, r.2.1⟩ D x₀
  let T₀ := discTransport k (a := S.discSides Y y.1) (b := S'.discSides Y x'.1) hh
  rw [sum_eqOffStar hR hV hE g₀ _ (fun g => (off * ((wt g *
      ∏ u' ∈ A, r.1 (gy.1 u') * r.1 (g.1 u')) * ∑ s : ∀ u' : A, G.Idx u' (gy.1 u') (g.1 u'),
        ∏ d ∈ (Route.cons a γ₀).darts.toFinset, G.dartCoeff gy g s d)) • T₀)
      (fun z g hg hz => ?_),
    sum_eqOffStar hR hV hE g₀ _ (fun g => (PivotalCategoryB.scalarDim k κ * (off *
      if (linkOf k p x₀ hR).Agree (Route.cons a γ₀) x g then wt g else 0)) • T₀)
      (fun z g hg hz => ?_)]
  · rw [← Finset.sum_smul, ← Finset.sum_smul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    rw [G.sum_extensions_loop_first r.1
      (fun i => by rw [← sq]; exact sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) wt
      (hlink.sweeps _ (isAcross_starLink k _ _ hR)) hnd
      (linearIndependent_fan _ _ hR _ fun u' w' h => absurd h List.not_mem_nil) hA rfl hx
      (fun g hg => ?_) _ (sum_scalarDim_mul_card_starInj k p κ a)]
    · ring
    · have hAV : A ⊆ (linkOf k p x₀ hR).scopeVerts (Route.cons a γ₀) R :=
        hAγ ▸ Finset.subset_union_left
      have h := prod_starEdgeFactor_mul W ⟨r.1, r.2.1⟩ hAV (Finset.empty_subset _) hsA hsB g.1
      rw [Finset.prod_empty, mul_one] at h
      rw [sweepWeight_eq_of_closed hnd, ← hA]
      show (∏ t ∈ R, (linkOf k p x₀ hR).weight t g) * _ = _
      rw [h]
      have hd0 := (linkOf k p x₀ hR).dim_ne_zero (g.1 a)
      simp only [linkOf, starLink] at hd0 ⊢
      field_simp
  · have hzoff := hz.eqOffStar
    rw [dif_pos ((htgt z hzoff).trans ht)]
    have hiff := readsEnd_iff_agree (hR := hR) W.source_strictMono rfl hfan hgy hx (g' := g)
    by_cases hgx : (linkOf k p x₀ hR).Agree (Route.cons a γ₀) x g
    · rw [if_pos hgx]
      have hzy : y = z.restrict W.source W.source_strictMono W.image_source_mem k :=
        (hiff.2 hgx).unique (hz.readsEnd W.source_strictMono W.image_source_mem)
      refine (congrArg (PivotalCategoryB.scalarDim k κ • ·) (smul_discTransport_comp k _ hh
        (W.stateWeight k ⟨r.1, r.2.1⟩ D z) 1
        ((TuraevViro.Excision.extractAt_comp_insertAt k S Y hzy).trans (one_smul k _).symm))).trans
          ((smul_smul _ _ _).trans (congrArg (· • T₀) ?_))
      rw [stateWeight_eq_offWeight_mul hV W ⟨r.1, r.2.1⟩ D hpos hinj hall hz]
      simp only [off, wt, linkOf, starLink]
      ring
    · rw [if_neg hgx, mul_zero, mul_zero, zero_smul]
      have hne : y ≠ z.restrict W.source W.source_strictMono W.image_source_mem k := fun h => by
        have h' := hz.readsEnd W.source_strictMono W.image_source_mem
        rw [← h] at h'
        exact hgx (hiff.1 h')
      refine (congrArg (fun N => _ • (_ • (_ ∘ₗ N)))
        (TuraevViro.Excision.extractAt_comp_insertAt_of_ne k S Y hne)).trans ?_
      exact (congrArg (_ • ·)
        ((congrArg (_ • ·) (LinearMap.comp_zero _)).trans (smul_zero _))).trans
        (smul_zero _)
  · have hzoff := hz.eqOffStar
    rw [dif_pos ((htgt z hzoff).trans ht)]
    obtain ⟨h, he⟩ := extractAt_loop_insertAt_of_off k Y r κ hdisc W.source_strictMono
      W.image_source_mem rfl hfan hR hgy (hz.readsEnd W.source_strictMono W.image_source_mem) hAγ
    refine (smul_discTransport_comp k _ hh _ _ he).trans (congrArg (· • T₀) ?_)
    rw [stateWeight_eq_offWeight_mul hV W ⟨r.1, r.2.1⟩ D hpos hinj hall hz]
    exact (by intros; ring : ∀ a b c d e : k, a * b * c * (d * e) = a * (b * c * d * e)) _ _ _ _ _

omit [Fintype ι] in
/-- **A loop at a vertex of the first surface alone** is its dimension on the map. -/
theorem map_comp_loopOperator_of_source {q : Fin n} (hq : W.source q ∉ Set.range W.target) :
    W.map k Y r D ∘ₗ
        loopOperator k S.toMap S.orientation S.base (S.colours Y) ⟨r.1, r.2.1⟩ (loopAt q κ) =
      PivotalCategoryB.scalarDim k κ • W.map k Y r D := by
  have : Finite L.OrdEdge := Subtype.finite
  have : Finite L.OrdTriangle := Subtype.finite
  let _ : Fintype (LabelledState k C L) := Fintype.ofFinite _
  have hdisc : ∀ d j, d.1.1 = q → S.face d ≠ Sum.inr j := fun d j hd hdf => by
    obtain ⟨δ', -, h1, -⟩ := exists_disc_target W hdf
    exact hq ⟨_, h1.trans (congrArg W.source hd)⟩
  obtain ⟨R, corners, hpos, hinj, hall⟩ := exists_linkCorners (Q := Q) (W.source q)
  obtain ⟨d₀, hd₀⟩ := S.vert_surjective q
  obtain ⟨γ, hγ, hlink⟩ :=
    exists_isDiscLink_source W hinj (congrArg W.source hd₀) hq hpos hall
  have hfan := isFanRoute_of_off (fun d j hd => hdisc d j (hd.trans hd₀)) hd₀ hγ
  obtain ⟨u, γ₀, rfl, hnd⟩ := exists_eq_cons_of_darts_ne_nil hfan.ne_nil
    (hγ ▸ nodup_map_fst_fanSides S W.source_strictMono.injective d₀)
  refine TuraevViro.Excision.ext_extractAt k S' Y fun x' => ext_insertAt Y fun y => ?_
  rw [LinearMap.comp_smul, LinearMap.smul_comp]
  rw [LinearMap.comp_assoc, LinearMap.comp_assoc, LinearMap.comp_assoc]
  rw [extractAt_map_comp, extractAt_map_comp, Finset.smul_sum]
  refine sum_eq_sum_of_eqOffStar (p := W.source q) fun x₀ => ?_
  have htgt : ∀ z, EqOffStar k (W.source q) x₀ z →
      z.restrict W.target W.target_strictMono W.image_target_mem k =
        x₀.restrict W.target W.target_strictMono W.image_target_mem k := fun z hz =>
    hz.restrict_eq W.target_strictMono W.image_target_mem hq
  by_cases ht : x₀.restrict W.target W.target_strictMono W.image_target_mem k = x'
  swap
  · refine Finset.sum_congr rfl fun z hz => ?_
    have hz' := htgt z (Finset.mem_filter.1 hz).2
    rw [dif_neg (fun h => ht (hz'.symm.trans h)), dif_neg (fun h => ht (hz'.symm.trans h)),
      smul_zero]
  have hsrc : ∀ z, EqOffStar k (W.source q) x₀ z →
      EqOffStar k q (x₀.restrict W.source W.source_strictMono W.image_source_mem k)
        (z.restrict W.source W.source_strictMono W.image_source_mem k) := fun z hz => by
    refine ⟨fun e h₁ h₂ => hz.1 (mapEdge W.source W.source_strictMono W.image_source_mem e)
      (fun h => h₁ (W.source_strictMono.injective h))
      (fun h => h₂ (W.source_strictMono.injective h)), fun t h₁ h₂ h₃ => ?_⟩
    exact hz.2 (mapTriangle W.source W.source_strictMono W.image_source_mem t)
      (fun h => h₁ (W.source_strictMono.injective h))
      (fun h => h₂ (W.source_strictMono.injective h))
      (fun h => h₃ (W.source_strictMono.injective h))
  by_cases hy : EqOffStar k q (x₀.restrict W.source W.source_strictMono W.image_source_mem k) y
  swap
  · refine Finset.sum_congr rfl fun z hz => ?_
    have hz' := hsrc z (Finset.mem_filter.1 hz).2
    split_ifs with h
    · have h1 := extractAt_loop_insertAt_eq_zero k S Y q ⟨r.1, r.2.1⟩ κ
        (y := y) (y' := z.restrict W.source W.source_strictMono W.image_source_mem k)
        fun h' => hy (hz'.trans h'.symm)
      have h2 := TuraevViro.Excision.extractAt_comp_insertAt_of_ne k S Y
        (x := y) (y := z.restrict W.source W.source_strictMono W.image_source_mem k)
        fun h' => hy (by rw [h']; exact hz')
      exact ((congrArg (fun N => _ • (_ ∘ₗ N)) h1).trans
        ((congrArg (_ • ·) (LinearMap.comp_zero _)).trans (smul_zero _))).trans
        ((congrArg (_ • ·) ((congrArg (fun N => _ • (_ ∘ₗ N)) h2).trans
          ((congrArg (_ • ·) (LinearMap.comp_zero _)).trans (smul_zero _))))
            |>.trans (smul_zero _)).symm
    · rw [smul_zero]
  exact sum_class_of_source k W Y r D κ hq hpos hinj hall hnd hfan hlink ht hy

omit [Fintype ι] in
/-- The classes of states that meet a given one of the second surface, with a loop there. -/
theorem sum_class_of_target {q : Fin n'} (hq : W.target q ∉ Set.range W.source)
    {corners : Finset (Fin m) → Fin 3 → Fin m} {R : Finset (Finset (Fin m))}
    (hpos : ∀ t ∈ R, ![W.target q, corners t 0, corners t 1, corners t 2] ∈ Q)
    (hinj : Set.InjOn (fun t => Finset.univ.image (corners t)) R)
    (hall : ∀ x y z, ![W.target q, x, y, z] ∈ Q →
      ∃ t ∈ R, Finset.univ.image (corners t) = {x, y, z})
    {a : Fin m} {γ γf : Route (Fin m) a a} (hperm : γ.darts.Perm (γf.darts.map Prod.swap))
    (hn : (γf.darts.map Prod.fst).Nodup) (hfan : IsFanRoute S' W.target q γf)
    (hlink : IsDiscLink corners R γ (Route.nil a))
    [Fintype (LabelledState k C L)] {x₀ : LabelledState k C L} {x' : LabelledState k C K'}
    {y : LabelledState k C K}
    (hs : x₀.restrict W.source W.source_strictMono W.image_source_mem k = y)
    (hx : EqOffStar k q (x₀.restrict W.target W.target_strictMono W.image_target_mem k) x') :
    ∑ z ∈ Finset.univ.filter (EqOffStar k (W.target q) x₀),
        (if h : z.restrict W.source W.source_strictMono W.image_source_mem k = y then
          W.stateWeight k ⟨r.1, r.2.1⟩ D z •
            ((extractAt k S' Y x' ∘ₗ
              loopOperator k S'.toMap S'.orientation S'.base (S'.colours Y) ⟨r.1, r.2.1⟩
                (loopAt q κ)) ∘ₗ
              insertAt k S' Y (z.restrict W.target W.target_strictMono W.image_target_mem k) ∘ₗ
              discTransport k (fun j => (S.discSides_congr Y (congrArg Sigma.fst h.symm) j).trans
                (W.discSides_eq Y z.1 j)))
        else 0) =
      ∑ z ∈ Finset.univ.filter (EqOffStar k (W.target q) x₀),
        PivotalCategoryB.scalarDim k κ •
          (if h : z.restrict W.source W.source_strictMono W.image_source_mem k = y then
            W.stateWeight k ⟨r.1, r.2.1⟩ D z •
              (extractAt k S' Y x' ∘ₗ
                insertAt k S' Y (z.restrict W.target W.target_strictMono W.image_target_mem k) ∘ₗ
                discTransport k (fun j => (S.discSides_congr Y (congrArg Sigma.fst h.symm) j).trans
                  (W.discSides_eq Y z.1 j)))
          else 0) := by
  set p := W.target q with hpdef
  have hdisc : ∀ d j, d.1.1 = q → S'.face d ≠ Sum.inr j := fun d j hd hdf => by
    obtain ⟨e, -, h1, -⟩ := W.exists_side_source
      ((StringNet.mem_walk_base_iff S'.toMap S'.base.2 (Sum.inr j) d).2 hdf)
    exact hq ⟨_, h1.trans (congrArg W.target hd)⟩
  have hR : ∀ t ∈ R, Function.Injective ![p, corners t 0, corners t 1, corners t 2] := fun t ht =>
    (W.isOrientation.1 _ (hpos t ht)).1
  obtain ⟨u₁, γ', rfl, hnd, hturn, T₀, hT₀⟩ :=
    exists_fan_insert k p (readLabels k x₀) (readStates k x₀) hR hlink hperm hn
  set B := γ'.verts.toFinset with hB
  have hBγ : B = (Route.cons a γ').verts.toFinset := by
    simp [hB, Route.verts, Finset.insert_eq_of_mem (List.mem_toFinset.2 γ'.last_mem)]
  have hsA : ∀ u', s(p, u') ∈ Set.range (fun e : K.OrdEdge =>
      s(W.source e.1.1, W.source e.1.2)) ↔ u' ∈ (∅ : Finset (Fin m)) := fun u' =>
    iff_of_false (not_mem_range_edgePair hq) (Finset.notMem_empty _)
  have hsB : ∀ u', s(p, u') ∈ Set.range (fun e : K'.OrdEdge =>
      s(W.target e.1.1, W.target e.1.2)) ↔ u' ∈ B := fun u' => by
    rw [hpdef, mem_range_edgePair_iff W.target_strictMono.injective, hBγ, List.mem_toFinset,
      hfan.mem_verts_iff]
  have hsrc : ∀ z, EqOffStar k p x₀ z →
      z.restrict W.source W.source_strictMono W.image_source_mem k =
        x₀.restrict W.source W.source_strictMono W.image_source_mem k := fun z hz =>
    hz.restrict_eq W.source_strictMono W.image_source_mem hq
  obtain ⟨gz, hgz⟩ := exists_readsEnd W.target_strictMono W.image_target_mem rfl hx
  obtain ⟨z', hz'⟩ := hgz.exists_lab (hR := hR) W.target_strictMono rfl hfan
  have hh : ∀ j, S.discSides Y y.1 j = S'.discSides Y x'.1 j := fun j =>
    ((S.discSides_congr Y (congrArg Sigma.fst hs.symm) j).trans (W.discSides_eq Y x₀.1 j)).trans
      (discSides_eq_of_eqOffStar k S' Y q hdisc hx j)
  have hV := mem_scopeVerts_iff k (readLabels k x₀) (readStates k x₀) hR W.isOrientation
    W.isManifold hpos hall hturn
  have hE := mem_scopeEdges_iff k (readLabels k x₀) (readStates k x₀) hR W.isOrientation
    W.isManifold hpos hall hturn
  let g₀ : (Fin m → SimpleClass C) × (Sym2 (Fin m) → StateIndex k C) :=
    (fun _ => SimpleClass.unit k C, fun _ => Classical.arbitrary _)
  let G := starConjugation k p κ (readLabels k x₀) (readStates k x₀) corners R hR
  let γ₁ : Route (Fin m) u₁ a := Route.cons u₁ (Route.nil a)
  let wt : (Fin m → SimpleClass C) × (Sym2 (Fin m) → StateIndex k C) → k := fun g =>
    (∏ t ∈ R, (linkOf k p x₀ hR).weight t g) *
      ∏ u' ∈ (linkOf k p x₀ hR).scopeVerts γ₁ R, starEdgeFactor p W ⟨r.1, r.2.1⟩ u' (g.1 u')
  let off := offWeight p W ⟨r.1, r.2.1⟩ D x₀
  let T' := discTransport k (a := S.discSides Y y.1) (b := S'.discSides Y x'.1) hh
  rw [sum_eqOffStar hR hV hE g₀ _ (fun g => (off * ((wt g *
      ∏ u' ∈ B, r.1 (g.1 u') * r.1 (gz.1 u')) * ∑ s : ∀ u' : B, G.Idx u' (g.1 u') (gz.1 u'),
        ∏ d ∈ (Route.cons a γ').darts.toFinset, G.dartCoeff g gz s d)) • T')
      (fun z g hg hz => ?_),
    sum_eqOffStar hR hV hE g₀ _ (fun g => (PivotalCategoryB.scalarDim k κ * (off *
      if (linkOf k p x₀ hR).Agree (Route.cons a γ') z' g then wt g else 0)) • T')
      (fun z g hg hz => ?_)]
  · rw [← Finset.sum_smul, ← Finset.sum_smul, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    have hne : u₁ ≠ a := (mem_states_of_fan W.target_strictMono W.image_target_mem rfl hfan
      (u := u₁) (w := a) (Route.mk_mem_edges (d := (a, u₁)) List.mem_cons_self)).2.2.1
    rw [G.sum_extensions_loop_second r.1
      (fun i => by rw [← sq]; exact sq_eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)) wt hnd T₀
      (hT₀ g₀) (linearIndependent_fan _ _ hR _ fun u' w' h =>
        (mem_states_of_fan W.target_strictMono W.image_target_mem rfl hfan h).2.2.1)
      hB rfl hz' (fun g hg => ?_)
      (fun g hg u' w' huw => (LinkData.mem_extensions _).1 hg |>.2.2 u' w'
        ((hE u' w').2 (mem_states_of_fan W.target_strictMono W.image_target_mem rfl hfan huw)))
      _ (sum_scalarDim_mul_card_starInj_left k p κ a)]
    · ring
    · have hBV : B ⊆ (linkOf k p x₀ hR).scopeVerts γ₁ R := fun u' hu' => by
        rw [hBγ, List.mem_toFinset, hfan.mem_verts_iff] at hu'
        obtain ⟨d, hd, rfl⟩ := hu'
        refine (hV _).2 ⟨fun e => d.2.1 (hd.trans (W.target_strictMono.injective e)), ?_⟩
        simpa [hpdef, ← hd] using W.image_target_mem _ d.2.2
      have hγ₁ : γ₁.verts.Nodup := by simp [γ₁, Route.verts, hne]
      have hsub : γ₁.verts.toFinset ⊆ (linkOf k p x₀ hR).scopeVerts γ₁ R :=
        Finset.subset_union_left
      have h := prod_starEdgeFactor_mul W ⟨r.1, r.2.1⟩ (Finset.empty_subset _) hBV hsA hsB g.1
      rw [Finset.prod_empty, mul_one, Finset.sdiff_empty] at h
      replace h := h.trans (Finset.prod_sdiff hsub).symm
      dsimp only at h
      rw [sweepWeight_eq_of_nodup hγ₁]
      show (∏ t ∈ R, (linkOf k p x₀ hR).weight t g) * _ * _ = _
      rw [mul_assoc, h,
        show γ₁.verts.toFinset = {u₁, a} by simp [γ₁, Route.verts], Finset.prod_pair hne]
      simp only [linkOf, starLink]
      ring
  · have hzoff := hz.eqOffStar
    rw [dif_pos ((hsrc z hzoff).trans hs)]
    have hiff := readsEnd_iff_agree (hR := hR) W.target_strictMono rfl hfan hgz hz' (g' := g)
    by_cases hgx : (linkOf k p x₀ hR).Agree (Route.cons a γ') z' g
    · rw [if_pos hgx]
      have hzx : z.restrict W.target W.target_strictMono W.image_target_mem k = x' :=
        ((hiff.2 hgx).unique (hz.readsEnd W.target_strictMono W.image_target_mem)).symm
      refine (congrArg (PivotalCategoryB.scalarDim k κ • ·) (smul_comp_discTransport k _ hh
        (W.stateWeight k ⟨r.1, r.2.1⟩ D z) 1
        ((TuraevViro.Excision.extractAt_comp_insertAt k S' Y hzx).trans (one_smul k _).symm))).trans
          ((smul_smul _ _ _).trans (congrArg (· • T') ?_))
      rw [stateWeight_eq_offWeight_mul hV W ⟨r.1, r.2.1⟩ D hpos hinj hall hz]
      simp only [off, wt, linkOf, starLink]
      ring
    · rw [if_neg hgx, mul_zero, mul_zero, zero_smul]
      have hne : z.restrict W.target W.target_strictMono W.image_target_mem k ≠ x' := fun h => by
        have h' := hz.readsEnd W.target_strictMono W.image_target_mem
        rw [h] at h'
        exact hgx (hiff.1 h')
      refine (congrArg (fun N => _ • (_ • (N ∘ₗ _)))
        (TuraevViro.Excision.extractAt_comp_insertAt_of_ne k S' Y hne)).trans ?_
      exact (congrArg (_ • ·)
        ((congrArg (_ • ·) (LinearMap.zero_comp _)).trans (smul_zero _))).trans
        (smul_zero _)
  · have hzoff := hz.eqOffStar
    rw [dif_pos ((hsrc z hzoff).trans hs)]
    obtain ⟨h, he⟩ := extractAt_loop_insertAt_of_off k Y r κ hdisc W.target_strictMono
      W.image_target_mem rfl hfan hR (hz.readsEnd W.target_strictMono W.image_target_mem) hgz hBγ
    refine (smul_comp_discTransport k _ hh _ _ he).trans (congrArg (· • T') ?_)
    rw [stateWeight_eq_offWeight_mul hV W ⟨r.1, r.2.1⟩ D hpos hinj hall hz]
    exact (by intros; ring : ∀ a b c d e : k, a * b * c * (d * e) = a * (b * c * d * e)) _ _ _ _ _

omit [Fintype ι] in
/-- **A loop at a vertex of the second surface alone** is its dimension on the map. -/
theorem loopOperator_comp_map_of_target {q : Fin n'} (hq : W.target q ∉ Set.range W.source) :
    loopOperator k S'.toMap S'.orientation S'.base (S'.colours Y) ⟨r.1, r.2.1⟩ (loopAt q κ) ∘ₗ
        W.map k Y r D =
      PivotalCategoryB.scalarDim k κ • W.map k Y r D := by
  have : Finite L.OrdEdge := Subtype.finite
  have : Finite L.OrdTriangle := Subtype.finite
  let _ : Fintype (LabelledState k C L) := Fintype.ofFinite _
  have hdisc : ∀ d j, d.1.1 = q → S'.face d ≠ Sum.inr j := fun d j hd hdf => by
    obtain ⟨e, -, h1, -⟩ := W.exists_side_source
      ((StringNet.mem_walk_base_iff S'.toMap S'.base.2 (Sum.inr j) d).2 hdf)
    exact hq ⟨_, h1.trans (congrArg W.target hd)⟩
  obtain ⟨R, corners, hpos, hinj, hall⟩ := exists_linkCorners (Q := Q) (W.target q)
  obtain ⟨d₀, hd₀⟩ := S'.vert_surjective q
  obtain ⟨γf, hγf⟩ := exists_route_fanSides (S := S') (f := W.target) d₀
  obtain ⟨γ, hγ, hlink⟩ :=
    exists_isDiscLink_target_reverse W hinj (congrArg W.target hd₀) hq hpos hall
  have hfan := isFanRoute_of_off (fun d j hd => hdisc d j (hd.trans hd₀)) hd₀ hγf
  have hperm : γ.darts.Perm (γf.darts.map Prod.swap) := by
    rw [hγ, hγf]
    exact List.reverse_perm _
  have hn := hγf ▸ nodup_map_fst_fanSides S' W.target_strictMono.injective d₀
  refine TuraevViro.Excision.ext_extractAt k S' Y fun x' => ext_insertAt Y fun y => ?_
  refine ((map_comp_insertAt W Y r D (extractAt k S' Y x' ∘ₗ loopOperator k S'.toMap
    S'.orientation S'.base (S'.colours Y) ⟨r.1, r.2.1⟩ (loopAt q κ)) y).trans ?_).trans
      (((congrArg (PivotalCategoryB.scalarDim k κ • ·)
        (map_comp_insertAt W Y r D (extractAt k S' Y x') y)).symm.trans
        (by rw [LinearMap.comp_smul, LinearMap.smul_comp]; rfl)))
  rw [Finset.smul_sum]
  refine sum_eq_sum_of_eqOffStar (p := W.target q) fun x₀ => ?_
  have hsrc : ∀ z, EqOffStar k (W.target q) x₀ z →
      z.restrict W.source W.source_strictMono W.image_source_mem k =
        x₀.restrict W.source W.source_strictMono W.image_source_mem k := fun z hz =>
    hz.restrict_eq W.source_strictMono W.image_source_mem hq
  by_cases hs : x₀.restrict W.source W.source_strictMono W.image_source_mem k = y
  swap
  · refine Finset.sum_congr rfl fun z hz => ?_
    have hz' := hsrc z (Finset.mem_filter.1 hz).2
    rw [dif_neg (fun h => hs (hz'.symm.trans h)), dif_neg (fun h => hs (hz'.symm.trans h)),
      smul_zero]
  have htgt : ∀ z, EqOffStar k (W.target q) x₀ z →
      EqOffStar k q (x₀.restrict W.target W.target_strictMono W.image_target_mem k)
        (z.restrict W.target W.target_strictMono W.image_target_mem k) := fun z hz => by
    refine ⟨fun e h₁ h₂ => hz.1 (mapEdge W.target W.target_strictMono W.image_target_mem e)
      (fun h => h₁ (W.target_strictMono.injective h))
      (fun h => h₂ (W.target_strictMono.injective h)), fun t h₁ h₂ h₃ => ?_⟩
    exact hz.2 (mapTriangle W.target W.target_strictMono W.image_target_mem t)
      (fun h => h₁ (W.target_strictMono.injective h))
      (fun h => h₂ (W.target_strictMono.injective h))
      (fun h => h₃ (W.target_strictMono.injective h))
  by_cases hx : EqOffStar k q (x₀.restrict W.target W.target_strictMono W.image_target_mem k) x'
  swap
  · refine Finset.sum_congr rfl fun z hz => ?_
    have hz' := htgt z (Finset.mem_filter.1 hz).2
    split_ifs with h
    · have h1 := extractAt_loop_insertAt_eq_zero k S' Y q ⟨r.1, r.2.1⟩ κ
        (y := z.restrict W.target W.target_strictMono W.image_target_mem k) (y' := x')
        fun h' => hx (hz'.trans h')
      have h2 := TuraevViro.Excision.extractAt_comp_insertAt_of_ne k S' Y
        (x := z.restrict W.target W.target_strictMono W.image_target_mem k) (y := x')
        fun h' => hx (h' ▸ hz')
      refine Eq.trans (b := 0) ?_ (Eq.symm ?_)
      · refine (congrArg (W.stateWeight k ⟨r.1, r.2.1⟩ D z • ·)
          (LinearMap.ext fun v => ?_)).trans (smul_zero _)
        exact LinearMap.congr_fun h1 _
      · refine (congrArg (PivotalCategoryB.scalarDim k κ • ·) ((congrArg
          (W.stateWeight k ⟨r.1, r.2.1⟩ D z • ·) (LinearMap.ext fun v => ?_)).trans
            (smul_zero _))).trans (smul_zero _)
        exact LinearMap.congr_fun h2 _
    · rw [smul_zero]
  exact sum_class_of_target k W Y r D κ hq hpos hinj hall hperm hn hfan hlink hs hx

end ShortProofs.TuraevViroExtended
