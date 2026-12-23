/-
Integrals and push-forwards along the gluing map of a cut graph.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingIntegrals
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.ProductPush
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.Map
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.GlueFacts

/-!
# Push-forwards along the gluing map of a cut graph

Integration over the vertices of a cut graph is integration over those of its parts, so the
push-forward of a product of classes of the parts is the push-forward at the cut edge of the
product of their push-forwards.

## Main results

* `productIntegral_prod_projections`: a cross product in any order.
* `SepCut.productIntegral_pullback_cutMap`, `LoopCut.productIntegral_pullback_cutMap`.
* `SepCut.isPushforward`, `LoopCut.isPushforward`: the push-forward by cutting.
* `graphGlueFacts_of_isDeligneMumford`: the facts used for sums over graphs.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}}

/-- The pull-back of a cross product along projections composed with maps. -/
theorem pullback_piClass {N : ℕ} {X : Fin N → Type 1} [∀ i, TopologicalSpace (X i)] {Y : Type 1}
    [TopologicalSpace Y] (f : C(Y, ∀ i, X i)) (a : ∀ i, ComplexCohomology (X i)) :
    ComplexCohomology.pullback f (piClass a) = (List.ofFn fun i =>
      ComplexCohomology.pullback ⟨fun y => f y i, (continuous_apply i).comp f.continuous⟩
        (a i)).prod := by
  rw [piClass, map_list_prod, List.map_ofFn]
  exact congrArg List.prod (congrArg List.ofFn (funext fun i =>
    singularCohomologyRingMap_map ℂ _ _ _))

/-- A class pulled back along a projection and a map. -/
theorem pullback_proj_pullback {N : ℕ} {X : Fin N → Type 1} [∀ i, TopologicalSpace (X i)]
    {Y : Type 1} [TopologicalSpace Y] (w : Fin N) (f : C(X w, Y)) (a : ComplexCohomology Y) :
    ComplexCohomology.pullback ⟨fun x : ∀ i, X i => x w, continuous_apply w⟩
        (ComplexCohomology.pullback f a) =
      ComplexCohomology.pullback
        ⟨fun x : ∀ i, X i => f (x w), f.continuous.comp (continuous_apply w)⟩ a :=
  singularCohomologyRingMap_map ℂ f ⟨fun x : ∀ i, X i => x w, continuous_apply w⟩ a

/-- **The integral of a cross product of homogeneous classes taken in any order.** -/
theorem productIntegral_prod_projections (H : IntegralFacts M) {N : ℕ} {gs ns : Fin N → ℕ}
    (hs : ∀ w, 2 < 2 * gs w + ns w) {ι : Type} [Fintype ι] (e : ι ≃ Fin N)
    (ψ : ∀ i, ComplexCohomology (M.space (gs (e i)) (ns (e i))))
    (hψ : ∀ i, ∃ k, IsPureDegree k (ψ i)) {l : List ι} (hl : l.Nodup) (hmem : ∀ i, i ∈ l) :
    M.productIntegral gs ns (l.map fun i => ComplexCohomology.pullback
        ⟨fun x : ∀ w, M.space (gs w) (ns w) => x (e i), continuous_apply _⟩ (ψ i)).prod =
      ∏ i, M.integral (gs (e i)) (ns (e i)) (ψ i) := by
  obtain ⟨a, rfl⟩ : ∃ a : ∀ w, ComplexCohomology (M.space (gs w) (ns w)),
      (fun i => a (e i)) = ψ :=
    ⟨Equiv.piCongrLeft (fun w => ComplexCohomology (M.space (gs w) (ns w))) e ψ,
      funext fun i => Equiv.piCongrLeft_apply_apply _ _ _ _⟩
  set F : Fin N → ComplexCohomology (∀ w, M.space (gs w) (ns w)) := fun w =>
    ComplexCohomology.pullback
      ⟨fun x : ∀ w, M.space (gs w) (ns w) => x w, continuous_apply w⟩ (a w) with hF
  have hperm : (l.map e).Perm (List.finRange N) :=
    (List.perm_ext_iff_of_nodup (hl.map e.injective) (List.nodup_finRange N)).2 fun w =>
      iff_of_true (List.mem_map.2 ⟨e.symm w, hmem _, e.apply_symm_apply w⟩) (List.mem_finRange w)
  have hlist : (l.map fun i => ComplexCohomology.pullback
      ⟨fun x : ∀ w, M.space (gs w) (ns w) => x (e i), continuous_apply _⟩ (a (e i))) =
      (l.map e).map F := by
    rw [List.map_map]
    rfl
  rw [hlist, Equiv.prod_comp e fun w => M.integral (gs w) (ns w) (a w)]
  have hnat : M.productIntegral gs ns ((List.finRange N).map F).prod =
      ∏ w, M.integral (gs w) (ns w) (a w) := by
    rw [← List.ofFn_eq_map]
    exact H.integrates N gs ns a
  have hpure : ∀ w, ∃ k, IsPureDegree k (a w) := fun w => by
    obtain ⟨i, rfl⟩ := e.surjective w
    exact hψ i
  by_cases heven : ∀ w, ∃ k, Even k ∧ IsPureDegree k (a w)
  · rw [(hperm.map F).prod_eq' (List.pairwise_of_forall_mem_list ?_), hnat]
    intro x hx y _
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨k, hk, hw⟩ := heven w
    exact (isEvenClass_of_isPureDegree hk (hw.pullback _)).commute y
  · obtain ⟨w, hw⟩ := not_forall.1 heven
    obtain ⟨ε, hε⟩ := exists_sign_prod_eq (hperm.map F) fun x hx => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.1 hx
      obtain ⟨k, hk⟩ := hpure v
      exact ⟨k, hk.pullback _⟩
    obtain ⟨k, hk⟩ := hpure w
    have h0 : M.integral (gs w) (ns w) (a w) = 0 :=
      H.eq_zero (hs w) hk fun h => hw ⟨k, h ▸ even_two_mul _, hk⟩
    rw [hε, map_smul, hnat, Finset.prod_eq_zero (Finset.mem_univ w) h0, smul_zero]

/-- **Integration over a product kills the classes of odd degree.** -/
theorem productIntegral_eq_zero_of_odd (hM : M.IsDeligneMumford) {N : ℕ} {gs ns : Fin N → ℕ}
    (hs : ∀ w, 2 < 2 * gs w + ns w) {k : ℕ} (hk : Odd k)
    {x : ComplexCohomology (∀ w, M.space (gs w) (ns w))} (hx : IsPureDegree k x) :
    M.productIntegral gs ns x = 0 := by
  have H := integralFacts_of_isDeligneMumford hM
  suffices ∀ z, M.productIntegral gs ns (degreePart _ k z) = 0 by
    have h := this x
    rwa [hx.degreePart_eq, if_pos rfl] at h
  intro z
  induction mem_span_piClass (fun w => finiteDimensional_cohomology_space hM (hs w)) z
    using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    choose d hd using ha
    have hp : IsPureDegree (∑ w, d w) (piClass a) :=
      isPureDegree_prod _ d fun w => (hd w).pullback _
    rw [hp.degreePart_eq]
    split_ifs with h
    · rw [piClass, H.integrates N gs ns a]
      by_contra hne
      refine Nat.not_odd_iff_even.2 (Finset.even_sum _ fun w _ => ?_) (h ▸ hk)
      by_contra hw
      refine hne (Finset.prod_eq_zero (Finset.mem_univ w) (H.eq_zero (hs w) (hd w) fun h => ?_))
      exact hw (h ▸ even_two_mul _)
    · exact map_zero _
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, add_zero]
  | smul t y _ hy => rw [map_smul, map_smul, hy, smul_zero]

namespace Cut

variable {g n : ℕ}

/-- The map to a vertex of a full part keeps the integrals. -/
theorem Part.integral_pullback_vertexMap (hM : M.IsDeligneMumford) {Γ : StableGraph g n}
    {h m : ℕ} {L : StableGraph h m} {q : Part Γ L} (hq : q.IsFull) (v : Fin L.numVertices)
    (a : ComplexCohomology (M.space (L.genus v) (L.valence v))) :
    M.integral (Γ.genus (q.vertex v)) (Γ.valence (q.vertex v))
        (ComplexCohomology.pullback (vertexMap M hq v) a) =
      M.integral (L.genus v) (L.valence v) a := by
  have hcast : ∀ {g' n' g'' n'' : ℕ} (hg : g' = g'') (hn : n' = n'')
      (a : ComplexCohomology (M.space g'' n'')),
      M.integral g' n' (ComplexCohomology.pullback (castMap M hg hn) a) = M.integral g'' n'' a := by
    intro g' n' g'' n'' hg hn a
    subst hg hn
    exact congrArg _ (DFunLike.congr_fun (singularCohomologyRingMap_id ℂ) a)
  rw [vertexMap, ← singularCohomologyRingMap_map, hcast]
  exact integral_pullback_relabel hM (L.two_lt_valence v) _ a

namespace SepCut

variable {Γ : StableGraph g n} {e : Fin Γ.numEdges} {s : Split g n}
  {L : StableGraph s.genusFst (s.legs.card + 1)} {R : StableGraph s.genusSnd (s.legsᶜ.card + 1)}

/-- **Integration over a cut graph is that over its sides.** -/
theorem productIntegral_pullback_cutMap (hM : M.IsDeligneMumford) (d : SepCut Γ e s L R)
    (u : ComplexCohomology (∀ v, M.space (L.genus v) (L.valence v)))
    (w : ComplexCohomology (∀ v, M.space (R.genus v) (R.valence v))) :
    M.productIntegral Γ.genus Γ.valence
        (ComplexCohomology.pullback (cutMap M d) (pairClass u w)) =
      M.productIntegral L.genus L.valence u * M.productIntegral R.genus R.valence w := by
  have H := integralFacts_of_isDeligneMumford hM
  induction mem_span_piClass (fun v => finiteDimensional_cohomology_space hM (L.two_lt_valence v)) u
    using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, ha, rfl⟩ := hu
    induction mem_span_piClass (fun v => finiteDimensional_cohomology_space hM (R.two_lt_valence v))
      w using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨b, hb, rfl⟩ := hw
      let π : Fin L.numVertices ⊕ Fin R.numVertices ≃ Fin Γ.numVertices :=
        Equiv.ofBijective _ d.bijective_vertex
      let ψ : ∀ i, ComplexCohomology (M.space (Γ.genus (π i)) (Γ.valence (π i))) :=
        Sum.rec (fun v => ComplexCohomology.pullback (Part.vertexMap M d.isFull_fst v) (a v))
          fun v => ComplexCohomology.pullback (Part.vertexMap M d.isFull_snd v) (b v)
      have hψ : ∀ i, ∃ k, IsPureDegree k (ψ i) := by
        rintro (v | v)
        exacts [(ha v).imp fun _ h => h.pullback _, (hb v).imp fun _ h => h.pullback _]
      have key := productIntegral_prod_projections H Γ.two_lt_valence π ψ hψ
        (l := (List.finRange _).map Sum.inl ++ (List.finRange _).map Sum.inr)
        (List.nodup_append.2 ⟨(List.nodup_finRange _).map Sum.inl_injective,
          (List.nodup_finRange _).map Sum.inr_injective, by simp⟩)
        (by rintro (v | v) <;> simp)
      rw [piClass, piClass, H.integrates, H.integrates, pairClass, map_mul,
        singularCohomologyRingMap_map, singularCohomologyRingMap_map, ← piClass, ← piClass,
        pullback_piClass, pullback_piClass, List.ofFn_eq_map, List.ofFn_eq_map, ← List.prod_append]
      refine Eq.trans (congrArg _ (congrArg List.prod ?_)) (key.trans ?_)
      · rw [List.map_append, List.map_map, List.map_map]
        exact congrArg₂ (· ++ ·)
          (List.map_congr_left fun v _ => (pullback_proj_pullback
            (X := fun w => M.space (Γ.genus w) (Γ.valence w)) (d.fst.vertex v)
            (Part.vertexMap M d.isFull_fst v) (a v)).symm)
          (List.map_congr_left fun v _ => (pullback_proj_pullback
            (X := fun w => M.space (Γ.genus w) (Γ.valence w)) (d.snd.vertex v)
            (Part.vertexMap M d.isFull_snd v) (b v)).symm)
      · rw [Fintype.prod_sum_type]
        exact congrArg₂ (· * ·)
          (Finset.prod_congr rfl fun v _ => Part.integral_pullback_vertexMap hM d.isFull_fst v _)
          (Finset.prod_congr rfl fun v _ => Part.integral_pullback_vertexMap hM d.isFull_snd v _)
    | zero => simp [pairClass]
    | add y z _ _ hy hz => simp only [pairClass_add_right, map_add, hy, hz, mul_add]
    | smul t y _ hy =>
      simp only [pairClass_smul_right, map_smul, hy, smul_eq_mul]
      ring
  | zero => simp [pairClass]
  | add y z _ _ hy hz => simp only [pairClass_add_left, map_add, hy, hz, add_mul]
  | smul t y _ hy =>
    simp only [pairClass_smul_left, map_smul, hy, smul_eq_mul]
    ring

/-- **The push-forward from a cut graph**: push forward from the two sides, then along the
gluing at the cut edge. -/
theorem isPushforward (hM : M.IsDeligneMumford) (d : SepCut Γ e s L R)
    {aL : ComplexCohomology (∀ v, M.space (L.genus v) (L.valence v))}
    {aR : ComplexCohomology (∀ v, M.space (R.genus v) (R.valence v))}
    {bL : ComplexCohomology (M.space s.genusFst (s.legs.card + 1))}
    {bR : ComplexCohomology (M.space s.genusSnd (s.legsᶜ.card + 1))}
    (hL : IsPushforward (M.glueGraph L) (M.productIntegral L.genus L.valence)
      (M.integral s.genusFst (s.legs.card + 1)) aL bL)
    (hR : IsPushforward (M.glueGraph R) (M.productIntegral R.genus R.valence)
      (M.integral s.genusSnd (s.legsᶜ.card + 1)) aR bR)
    {b : ComplexCohomology (M.space g n)}
    (hb : IsPushforward (s.glue M.toModularGluingData)
      (pairIntegral M s.genusFst (s.legs.card + 1) s.genusSnd (s.legsᶜ.card + 1))
      (M.integral g n) (pairClass bL bR) b) :
    IsPushforward (M.glueGraph Γ) (M.productIntegral Γ.genus Γ.valence) (M.integral g n)
      (ComplexCohomology.pullback (cutMap M d) (pairClass aL aR)) b := by
  have H := integralFacts_of_isDeligneMumford hM
  let Q := (M.productIntegral Γ.genus Γ.valence).comp
    (ComplexCohomology.pullback (cutMap M d)).toLinearMap
  have h1 : IsPushforward (cutMap M d) (M.productIntegral Γ.genus Γ.valence) Q
      (ComplexCohomology.pullback (cutMap M d) (pairClass aL aR)) (pairClass aL aR) := fun γ => by
    simp [Q]
  have h2 := isPushforward_prodMap (finiteDimensional_cohomology_space hM s.stable_fst) (Q := Q)
    (fun u w => productIntegral_pullback_cutMap hM d u w) (pairIntegral_cross hM _ _ _ _)
    (fun k hk y hy => productIntegral_eq_zero_of_odd hM R.two_lt_valence hk hy)
    (fun k hk y hy => (integralFacts_of_isDeligneMumford hM).eq_zero s.stable_snd hy fun h =>
      Nat.not_odd_iff_even.2 (h ▸ even_two_mul _) hk) hL hR
  have heq : (s.glue M.toModularGluingData).comp
      (((M.glueGraph L).prodMap (M.glueGraph R)).comp (cutMap M d)) = M.glueGraph Γ :=
    ContinuousMap.ext fun x => (d.glueGraph_eq hM x).symm
  exact heq ▸ IsPushforward.comp (IsPushforward.comp h1 h2) hb

end SepCut

namespace LoopCut

variable {Γ : StableGraph g n} {e : Fin Γ.numEdges} {z : {g' : Fin g // (g' : ℕ) + 1 = g}}
  {L : StableGraph (z.1 : ℕ) (n + 2)}

/-- **Integration over a cut graph is that over the part.** -/
theorem productIntegral_pullback_cutMap (hM : M.IsDeligneMumford) (d : LoopCut Γ e z L)
    (u : ComplexCohomology (∀ v, M.space (L.genus v) (L.valence v))) :
    M.productIntegral Γ.genus Γ.valence (ComplexCohomology.pullback (cutMap M d) u) =
      M.productIntegral L.genus L.valence u := by
  have H := integralFacts_of_isDeligneMumford hM
  induction mem_span_piClass (fun v => finiteDimensional_cohomology_space hM (L.two_lt_valence v)) u
    using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, ha, rfl⟩ := hu
    have key := productIntegral_prod_projections H Γ.two_lt_valence
      (Equiv.ofBijective _ d.bijective_vertex)
      (fun v => ComplexCohomology.pullback (Part.vertexMap M d.isFull v) (a v))
      (fun v => (ha v).imp fun _ h => h.pullback _) (List.nodup_finRange _) List.mem_finRange
    rw [piClass, H.integrates, ← piClass, pullback_piClass, List.ofFn_eq_map]
    refine Eq.trans (congrArg _ (congrArg List.prod
      (List.map_congr_left fun v _ => (pullback_proj_pullback
        (X := fun w => M.space (Γ.genus w) (Γ.valence w)) (d.part.vertex v)
        (Part.vertexMap M d.isFull v) (a v)).symm)))
      (key.trans (Finset.prod_congr rfl fun v _ => ?_))
    exact Part.integral_pullback_vertexMap hM d.isFull v _
  | zero => simp
  | add y z _ _ hy hz => simp only [map_add, hy, hz]
  | smul t y _ hy => simp only [map_smul, hy]

/-- **The push-forward from a cut graph**: push forward from the part, then along the gluing at
the cut edge. -/
theorem isPushforward (hM : M.IsDeligneMumford) (d : LoopCut Γ e z L)
    {a : ComplexCohomology (∀ v, M.space (L.genus v) (L.valence v))}
    {bL : ComplexCohomology (M.space (z.1 : ℕ) (n + 2))}
    (hL : IsPushforward (M.glueGraph L) (M.productIntegral L.genus L.valence)
      (M.integral (z.1 : ℕ) (n + 2)) a bL)
    {b : ComplexCohomology (M.space g n)}
    (hb : IsPushforward (M.glueNonsep (n := n) z.2).hom (M.integral (z.1 : ℕ) (n + 2))
      (M.integral g n) bL b) :
    IsPushforward (M.glueGraph Γ) (M.productIntegral Γ.genus Γ.valence) (M.integral g n)
      (ComplexCohomology.pullback (cutMap M d) a) b := by
  have h1 : IsPushforward (cutMap M d) (M.productIntegral Γ.genus Γ.valence)
      (M.productIntegral L.genus L.valence)
      (ComplexCohomology.pullback (cutMap M d) a) a := fun γ => by
    rw [← map_mul, productIntegral_pullback_cutMap hM d]
  have heq : (M.glueNonsep (n := n) z.2).hom.comp ((M.glueGraph L).comp (cutMap M d)) =
      M.glueGraph Γ :=
    ContinuousMap.ext fun x => (d.glueGraph_eq hM x).symm
  exact heq ▸ IsPushforward.comp (IsPushforward.comp h1 hL) hb

end LoopCut

end Cut

/-- **The calculus of gluing along cut graphs holds on Deligne–Mumford data.** -/
theorem graphGlueFacts_of_isDeligneMumford (hM : M.IsDeligneMumford) : GraphGlueFacts M where
  exists_isPushforward g n Γ α := by
    have hb := Γ.bounds
    have hv := Γ.numVertices_pos
    exact exists_isPushforward_space hM (by omega) _ _ α
  sep g n Γ e s L R d := by
    have hs : 2 < 2 * g + n := by
      have := s.stable_fst
      have := s.stable_snd
      have := s.genus_eq
      have := s.card_add_card_compl
      omega
    exact ⟨Cut.SepCut.cutMap M d, fun _ _ => rfl, fun _ _ => rfl, fun aL aR bL bR _ _ hL hR =>
      d.isPushforward hM hL hR
        (isPushforward_pushMap (exists_linearPush hM hs (splitGlue M s) _) _)⟩
  loop g n Γ e x L d := by
    have hb := L.bounds
    have hv := L.numVertices_pos
    exact ⟨Cut.LoopCut.cutMap M d, fun _ _ => rfl, fun a b _ hL =>
      d.isPushforward hM hL
        (isPushforward_pushMap (exists_loopPush_space hM g n _ x.2 (by omega)) b)⟩

end StableMappingClass.Recon
