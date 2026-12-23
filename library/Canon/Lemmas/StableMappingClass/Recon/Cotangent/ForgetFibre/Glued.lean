/-
The fibres of forgetting a point over curves with one node.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Transport
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GluingSquares.Smooth
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Transversal.Nodes
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.ForgetLifts
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionSquare
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.ForgetFibre.Bubbles

/-!
# The fibre over a glued smooth curve

Off finitely many points, a point over the gluing of smooth curves is the glued curve with a free
point, and so the gluing of the curves with that point on its side.  For a separating node the
side is determined, for a non-separating one the curve up to the exchange of the branches.

## Main results

* `exists_finite_glueNonsepNew_cover`, `exists_finite_glueSep_cover`: the covers of the fibres.
* `forget_eq_of_forget_glueNonsepNew`, `forget_eq_of_forget_glueSepLeft`,
  `forget_eq_of_forget_glueSepRight`: only the fibres over the curves glued lie above.
* `glueSepLeft_ne_sectionMap`, `glueSepRight_ne_sectionMap`: sections at marks of the other side.
-/

open Function Set Topology AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g g' g₁ g₂ n n₁ n₂ m : ℕ}

/-- One system of homeomorphisms glues curves and forgets points. -/
theorem exists_isGluingHomeomorph_forget (hM : M.IsDeligneMumford) :
    ∃ e, IsGluingHomeomorph M e ∧ ∀ (g n : ℕ) (h : 2 < 2 * g + n) (x : M.space g (n + 1)),
      e g n (M.forget h x) = forgetClass h (e g (n + 1) x) := by
  obtain ⟨e, hr, hs, hn, hg, hf, -⟩ := hM
  refine ⟨e, ⟨hr, hs, hn, fun g n Γ Cs C hC => hg g n Γ Cs C _ (slot_graphLeg Γ) hC⟩,
    fun g n h x => ?_⟩
  obtain ⟨C', hC'⟩ := exists_mk_eq (e g (n + 1) x)
  obtain ⟨C, hC⟩ := exists_isStabilisation h C'
  rw [← hC', forgetClass_eq h hC, ← hf g n h C' C hC, hC', Homeomorph.symm_apply_apply]

variable {e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n}

/-- A presented curve with a further free point of its part. -/
theorem IsPresentedIn.exists_snoc {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    {x : M.space g n} {P : Set (Sym2 X)} {μ : Fin n → X} {U : Set X}
    (hx : IsPresentedIn M e x P μ U) {z : X} (hzU : z ∈ U) (hzμ : z ∉ range μ)
    (hzP : ∀ s ∈ P, z ∉ s) :
    ∃ w : M.space g (n + 1), IsPresentedIn M e w P (Fin.snoc μ z) U := by
  obtain ⟨A, -, i, hi, hio, rfl, rfl, hm⟩ := hx
  obtain ⟨z', rfl⟩ := hzU
  have hfree : z' ∉ range A.mark ∪ A.branchSet := by
    rintro (⟨j, rfl⟩ | hz')
    · exact hzμ ⟨j, (hm j).symm⟩
    · obtain ⟨s, hs, hzs⟩ := mem_branchSet_iff.1 hz'
      exact hzP _ ⟨s, hs, rfl⟩ (Sym2.mem_map.2 ⟨z', hzs, rfl⟩)
  obtain ⟨D, hD⟩ := exists_isPresented_snoc ⟨z', hfree⟩
  refine ⟨(e g (n + 1)).symm (.mk D),
    ((show IsPresentedAt M e _ A.nodePairs (Fin.snoc A.mark z') from
      ⟨D, (e _ _).apply_symm_apply _, hD⟩).isPresentedIn hi hio).congr rfl (fun j => ?_) rfl⟩
  induction j using Fin.lastCases with
  | last => simp
  | cast j => simpa using hm j

/-- **Off finitely many points** a point over a curve is that curve with a free point. -/
theorem exists_finite_presentedIn_of_forget
    (hf : ∀ (g n : ℕ) (h : 2 < 2 * g + n) (x : M.space g (n + 1)),
      e g n (M.forget h x) = forgetClass h (e g (n + 1) x))
    (hs : 2 < 2 * g + n) (y : M.space g n) :
    ∃ C : StableNodalCurve g n, IsPresentedIn M e y C.nodePairs C.mark univ ∧
      moduliNodes (e g n y) = C.nodes ∧ ∃ T : Set (M.space g (n + 1)), T.Finite ∧
        ∀ x ∈ M.forget hs ⁻¹' {y} \ T, ∃ z ∉ range C.mark ∪ C.branchSet,
          IsPresentedIn M e x C.nodePairs (Fin.snoc C.mark z) univ ∧
            moduliNodes (e g (n + 1) x) = C.nodes := by
  obtain ⟨C, hC⟩ := exists_mk_eq (e g n y)
  have hy : IsPresentedAt M e y C.nodePairs C.mark := ⟨C, hC.symm, isPresented_self C⟩
  refine ⟨C, (hy.isPresentedIn (f := id) mdifferentiable_id IsOpenEmbedding.id).congr
    (by simp) (fun _ => rfl) range_id, by rw [← hC, moduliNodes_mk],
    e g (n + 1) ⁻¹' ({z | forgetClass hs z = .mk C} \ range (freeClass C)),
    (finite_contracted hs C).preimage (e g (n + 1)).injective.injOn, fun x hx => ?_⟩
  have hxC : forgetClass hs (e g (n + 1) x) = .mk C := by rw [← hf, hx.1, hC]
  obtain ⟨z, hz⟩ : e g (n + 1) x ∈ range (freeClass C) := by_contra fun hr => hx.2 ⟨hxC, hr⟩
  obtain ⟨D, hD⟩ := exists_isPresented_snoc z
  have hxD : e g (n + 1) x = .mk D := hz.symm.trans (freeClass_eq hD)
  refine ⟨z.1, z.2, ((show IsPresentedAt M e x C.nodePairs (Fin.snoc C.mark z.1) from
    ⟨D, hxD, hD⟩).isPresentedIn (f := id) mdifferentiable_id IsOpenEmbedding.id).congr (by simp)
    (fun _ => rfl) range_id, ?_⟩
  rw [hxD, moduliNodes_mk, hD.nodes_eq, ncard_nodePairs]

/-- **The fibre over a non-separating gluing of a smooth curve**: off finitely many points it is
glued from curves with a further point, unique up to exchanging the branches. -/
theorem exists_finite_glueNonsepNew_cover (hM : M.IsDeligneMumford) (h : g' + 1 = g)
    (hs : 2 < 2 * g + n) {p : M.space g' (n + 2)}
    (hp : p ∉ M.toModularGluingData.boundary g' (n + 2)) :
    ∃ T : Set (M.space g (n + 1)), T.Finite ∧
      M.forget hs ⁻¹' {M.glueNonsep (n := n) h p} \ T ⊆ range (glueNonsepNew M h) ∧
      ∀ w w', glueNonsepNew M h w ∈ M.forget hs ⁻¹' {M.glueNonsep (n := n) h p} \ T →
        glueNonsepNew M h w' = glueNonsepNew M h w →
        w' = w ∨ w' = (M.relabel (g := g')
          (Equiv.swap (Fin.last n).castSucc.castSucc (Fin.last (n + 1)).castSucc)).hom w := by
  obtain ⟨e, he, hf⟩ := exists_isGluingHomeomorph_forget hM
  obtain ⟨C, hy, hyC, T, hT, hfree⟩ :=
    exists_finite_presentedIn_of_forget hf hs (M.glueNonsep (n := n) h p)
  rw [he.moduliNodes_glueNonsep, he.moduliNodes_eq_zero_iff.2 hp, Nat.zero_add] at hyC
  refine ⟨T, hT, fun x hx => ?_, fun w w' hw hww' => ?_⟩
  · obtain ⟨z, hz, hxz, -⟩ := hfree x hx
    obtain ⟨a, b, hab, hpin⟩ := he.exists_presentedIn_of_glueNonsep hy
    obtain ⟨w, hw⟩ := hpin.exists_snoc (z := z) trivial (by
      rintro ⟨j, hj⟩
      induction j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last] at hj
        exact hz (.inr (hj ▸ mem_branchSet_iff.2 ⟨_, hab, Sym2.mem_mk_right a b⟩))
      | cast j =>
        induction j using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at hj
          exact hz (.inr (hj ▸ mem_branchSet_iff.2 ⟨_, hab, Sym2.mem_mk_left a b⟩))
        | cast j =>
          simp only [Fin.snoc_castSucc] at hj
          exact hz (.inl ⟨j, hj⟩))
      (fun s hs' hzs => hz (.inr (mem_branchSet_iff.2 ⟨s, hs'.1, hzs⟩)))
    refine ⟨w, ((he.presentedIn_glueNonsep (n := n + 1)
      (he.presentedIn_relabel hw (Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2))))
        h).congr ?_ (fun j => ?_) rfl).eq hxz⟩
    · rw [cycleIcc_symm_one, cycleIcc_symm_two]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [sdiff_union_self, union_eq_left.2 (singleton_subset_iff.2 hab)]
    · induction j using Fin.lastCases with
      | last => simp [cycleIcc_symm_zero]
      | cast j => simp [cycleIcc_symm_apply]
  · obtain ⟨z, -, -, hn⟩ := hfree _ hw
    set c := Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2)) with hc
    have hw0 : M.relabel (g := g') c w ∉ M.toModularGluingData.boundary g' (n + 1 + 2) := by
      rw [← he.moduliNodes_eq_zero_iff]
      have := (he.moduliNodes_glueNonsep h (M.relabel (g := g') c w)).symm.trans (hn.trans hyC.symm)
      omega
    have hinj : ∀ u, (M.relabel (g := g') c⁻¹).hom ((M.relabel (g := g') c).hom u) = u :=
        fun u => by
      rw [relabel_relabel, inv_mul_cancel, relabel_one_apply]
    rcases he.glueNonsep_eq_of_notMem_boundary h hw0 hww'.symm with he' | he'
    · exact .inl ((hinj w').symm.trans ((congrArg _ he').trans (hinj w)))
    · refine .inr ((hinj w').symm.trans ((congrArg _ he').trans ?_))
      show (M.relabel (g := g') c⁻¹).hom ((M.relabel (g := g') _).hom
        ((M.relabel (g := g') c).hom w)) = _
      rw [relabel_relabel, relabel_relabel, mul_assoc, Equiv.swap_mul_eq_mul_swap, ← mul_assoc,
        inv_mul_cancel, one_mul]
      congr 4
      · exact cycleIcc_symm_one n
      · exact cycleIcc_symm_two n

/-- Only the fibres over the curve glued and its exchange map into the fibre over the gluing. -/
theorem forget_eq_of_forget_glueNonsepNew (hM : M.IsDeligneMumford) (h : g' + 1 = g)
    (hs : 2 < 2 * g + n) (hs' : 2 < 2 * g' + (n + 2)) {p : M.space g' (n + 2)}
    (hp : p ∉ M.toModularGluingData.boundary g' (n + 2)) {w : M.space g' (n + 3)}
    (hw : M.forget hs (glueNonsepNew M h w) = M.glueNonsep (n := n) h p) :
    M.forget hs' w = p ∨ M.forget hs' w =
      (M.relabel (g := g') (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))).hom p := by
  obtain ⟨e, he⟩ := exists_isGluingHomeomorph M hM
  exact he.glueNonsep_eq_of_notMem_boundary h hp
    (hw.symm.trans (DFunLike.congr_fun (forget_comp_glueNonsepNew M hM h hs hs') w))

/-- Only the fibre over the first curve maps into the fibre over the gluing, from the left. -/
theorem forget_eq_of_forget_glueSepLeft (hM : M.IsDeligneMumford) (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = n) (hn : n ≠ 0) (hs : 2 < 2 * g + n) (hs₁ : 2 < 2 * g₁ + (n₁ + 1))
    {p : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)}
    (hp₁ : p.1 ∉ M.toModularGluingData.boundary g₁ (n₁ + 1))
    (hp₂ : p.2 ∉ M.toModularGluingData.boundary g₂ (n₂ + 1))
    {w : M.space g₁ (n₁ + 2) × M.space g₂ (n₂ + 1)}
    (hw : M.forget hs (glueSepLeft M h h' w) = M.glueSep h h' p) :
    (M.forget hs₁ w.1, w.2) = p := by
  obtain ⟨e, he⟩ := exists_isGluingHomeomorph M hM
  refine he.labelGlue_eq_of_notMem_boundary (hg := h) (l := blockLabel h') (.inl hn) hp₁ hp₂ ?_
  rw [labelGlue_blockLabel]
  exact hw.symm.trans (DFunLike.congr_fun (forget_comp_glueSepLeft M hM h h' hs hs₁) w)

/-- Only the fibre over the second curve maps into the fibre over the gluing, from the right. -/
theorem forget_eq_of_forget_glueSepRight (hM : M.IsDeligneMumford) (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = n) (hn : n ≠ 0) (hs : 2 < 2 * g + n) (hs₂ : 2 < 2 * g₂ + (n₂ + 1))
    {p : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)}
    (hp₁ : p.1 ∉ M.toModularGluingData.boundary g₁ (n₁ + 1))
    (hp₂ : p.2 ∉ M.toModularGluingData.boundary g₂ (n₂ + 1))
    {w : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 2)}
    (hw : M.forget hs (glueSepRight M h h' w) = M.glueSep h h' p) :
    (w.1, M.forget hs₂ w.2) = p := by
  obtain ⟨e, he⟩ := exists_isGluingHomeomorph M hM
  refine he.labelGlue_eq_of_notMem_boundary (hg := h) (l := blockLabel h') (.inl hn) hp₁ hp₂ ?_
  rw [labelGlue_blockLabel]
  exact hw.symm.trans (DFunLike.congr_fun (forget_comp_glueSepRight M hM h h' hs hs₂) w)

/-- **The fibre over a separating gluing of smooth curves**: off finitely many points it is glued
in one way, with the further point on one of the two sides, and on one only. -/
theorem exists_finite_glueSep_cover (hM : M.IsDeligneMumford) (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = n) (hn₁ : n₁ ≠ 0) (hs : 2 < 2 * g + n)
    {p : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)}
    (hp₁ : p.1 ∉ M.toModularGluingData.boundary g₁ (n₁ + 1))
    (hp₂ : p.2 ∉ M.toModularGluingData.boundary g₂ (n₂ + 1)) :
    ∃ T : Set (M.space g (n + 1)), T.Finite ∧
      M.forget hs ⁻¹' {M.glueSep h h' p} \ T ⊆
        range (glueSepLeft M h h') ∪ range (glueSepRight M h h') ∧
      (∀ w w', glueSepLeft M h h' w ∈ M.forget hs ⁻¹' {M.glueSep h h' p} \ T →
        glueSepLeft M h h' w' = glueSepLeft M h h' w → w' = w) ∧
      (∀ w w', glueSepRight M h h' w ∈ M.forget hs ⁻¹' {M.glueSep h h' p} \ T →
        glueSepRight M h h' w' = glueSepRight M h h' w → w' = w) ∧
      ∀ x ∈ M.forget hs ⁻¹' {M.glueSep h h' p} \ T,
        ¬(x ∈ range (glueSepLeft M h h') ∧ x ∈ range (glueSepRight M h h')) := by
  subst h'
  obtain ⟨e, he, hf⟩ := exists_isGluingHomeomorph_forget hM
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨C, hy, hyC, T, hT, hfree⟩ :=
    exists_finite_presentedIn_of_forget hf hs (M.glueSep h rfl (p₁, p₂))
  rw [he.moduliNodes_glueSep, he.moduliNodes_eq_zero_iff.2 hp₁,
    he.moduliNodes_eq_zero_iff.2 hp₂, Nat.zero_add] at hyC
  have hy' : IsPresentedIn M e (labelGlue M h (blockLabel rfl) (p₁, p₂)) C.nodePairs C.mark
      univ := by
    rw [labelGlue_blockLabel]
    exact hy
  obtain ⟨a, b, V, hab⟩ := he.exists_isSplitAt_of_labelGlue hy'
  have hl : n₁ + 1 + n₂ = n₁ + n₂ + 1 := Nat.succ_add _ _
  have hr : n₁ + (n₂ + 1) = n₁ + n₂ + 1 := rfl
  set c := Fin.cycleIcc (⟨n₁, by omega⟩ : Fin (n₁ + n₂ + 1)) (Fin.last (n₁ + n₂))
  set s₁ := Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1))
  set s₂ := Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1))
  set l := (blockLabel hl).trans c⁻¹
  have hL : ∀ x y, glueSepLeft M h rfl (x, y) =
      labelGlue M h l ((M.relabel (g := g₁) s₁).hom x, y) := fun x y => by
    rw [← relabel_comp_labelGlue, labelGlue_blockLabel]
    rfl
  have hR : ∀ x y, glueSepRight M h rfl (x, y) =
      labelGlue M h (blockLabel hr) (x, (M.relabel (g := g₂) s₂).hom y) := fun x y => by
    rw [labelGlue_blockLabel]
    rfl
  -- the values of the two labellings
  have hl₁ : ∀ i, l (Sum.inl i.castSucc) = (Fin.castAdd n₂ i).castSucc := fun i =>
    Equiv.Perm.inv_eq_iff_eq.2 (cycleIcc_block_castAdd hl i).symm
  have hl₂ : l (Sum.inl (Fin.last n₁)) = Fin.last (n₁ + n₂) :=
    Equiv.Perm.inv_eq_iff_eq.2 (cycleIcc_block_last hl).symm
  have hl₃ : ∀ i, l (Sum.inr i) = (Fin.natAdd n₁ i).castSucc := fun i =>
    Equiv.Perm.inv_eq_iff_eq.2 (cycleIcc_block_natAdd hl i).symm
  have hr₁ : ∀ i, blockLabel hr (Sum.inl i) = (Fin.castAdd n₂ i).castSucc := fun i =>
    Fin.ext (by simp [blockLabel])
  have hr₂ : ∀ i, blockLabel hr (Sum.inr (Fin.castSucc i)) = (Fin.natAdd n₁ i).castSucc := fun i =>
    Fin.ext (by simp [blockLabel])
  have hr₃ : blockLabel hr (Sum.inr (Fin.last n₂)) = Fin.last (n₁ + n₂) :=
    Fin.ext (by simp [blockLabel])
  -- one node, so smooth sides
  have hinj : ∀ {G N : ℕ} (σ : Equiv.Perm (Fin N)), Injective (M.relabel (g := G) σ).hom :=
    fun σ => LeftInverse.injective (g := (M.relabel σ⁻¹).hom) fun u => by
      rw [relabel_relabel, inv_mul_cancel, relabel_one_apply]
  refine ⟨T, hT, fun x hx => ?_, ?_, ?_, ?_⟩
  · obtain ⟨z, hz, hxz, -⟩ := hfree x hx
    have hzab : z ≠ a ∧ z ≠ b := ⟨fun he' => hz (.inr (he' ▸ mem_branchSet_iff.2
      ⟨_, hab.pair_mem, Sym2.mem_mk_left a b⟩)), fun he' => hz (.inr (he' ▸ mem_branchSet_iff.2
      ⟨_, hab.pair_mem, Sym2.mem_mk_right a b⟩))⟩
    by_cases hzV : z ∈ V
    · obtain ⟨w₁, hw₁⟩ := hab.fst.exists_snoc hzV (by
        rintro ⟨j, hj⟩
        induction j using Fin.lastCases with
        | last => exact hzab.1 (by simpa using hj.symm)
        | cast j => exact hz (.inl ⟨_, by simpa using hj⟩))
        fun s hs' hzs => hz (.inr (mem_branchSet_iff.2 ⟨s, hs'.1.1, hzs⟩))
      refine .inl ⟨(w₁, p₂), ?_⟩
      rw [hL]
      refine ((he.presentedIn_labelGlue (he.presentedIn_relabel hw₁ s₁) hab.snd
        disjoint_sdiff_right h l).congr ?_ (fun j => ?_)
          (union_sdiff_cancel hab.subset)).eq hxz
      · simp only [s₁, Equiv.symm_swap, Equiv.swap_apply_right, Fin.snoc_castSucc, Fin.snoc_last]
        rw [← inter_union_distrib_left, inter_eq_left.2 hab.cover, sdiff_union_self,
          union_eq_left.2 (singleton_subset_iff.2 hab.pair_mem)]
      · obtain ⟨t, rfl⟩ := l.surjective j
        rw [Equiv.symm_apply_apply]
        rcases t with t | t
        · induction t using Fin.lastCases with
          | last => simp [hl₂, s₁]
          | cast t => simp [hl₁, s₁, swap_last_castSucc, blockLabel]
        · simp only [hl₃, Sum.elim_inr, Fin.snoc_castSucc]
          rfl
    · obtain ⟨w₂, hw₂⟩ := hab.snd.exists_snoc ⟨trivial, hzV⟩ (by
        rintro ⟨j, hj⟩
        induction j using Fin.lastCases with
        | last => exact hzab.2 (by simpa using hj.symm)
        | cast j => exact hz (.inl ⟨_, by simpa using hj⟩))
        fun s hs' hzs => hz (.inr (mem_branchSet_iff.2 ⟨s, hs'.1.1, hzs⟩))
      refine .inr ⟨(p₁, w₂), ?_⟩
      rw [hR]
      refine ((he.presentedIn_labelGlue hab.fst (he.presentedIn_relabel hw₂ s₂)
        disjoint_sdiff_right h _).congr ?_ (fun j => ?_)
          (union_sdiff_cancel hab.subset)).eq hxz
      · simp only [s₂, Equiv.symm_swap, Equiv.swap_apply_right, Fin.snoc_castSucc, Fin.snoc_last]
        rw [← inter_union_distrib_left, inter_eq_left.2 hab.cover, sdiff_union_self,
          union_eq_left.2 (singleton_subset_iff.2 hab.pair_mem)]
      · obtain ⟨t, rfl⟩ := (blockLabel hr).surjective j
        rw [Equiv.symm_apply_apply]
        rcases t with t | t
        · simp [blockLabel]
        · induction t using Fin.lastCases with
          | last => simp [hr₃, s₂]
          | cast t =>
            simp only [hr₂, s₂, Sum.elim_inr, Equiv.symm_swap, swap_last_castSucc,
              Fin.snoc_castSucc]
            rfl
  · intro w w' hw hww'
    obtain ⟨z, -, -, hn⟩ := hfree _ hw
    have hnodes : moduliNodes (e g₁ (n₁ + 1 + 1) ((M.relabel (g := g₁) s₁).hom w.1)) = 0 ∧
        moduliNodes (e g₂ (n₂ + 1) w.2) = 0 := by
      have : moduliNodes (e g₁ (n₁ + 1 + 1) ((M.relabel (g := g₁) s₁).hom w.1)) +
          moduliNodes (e g₂ (n₂ + 1) w.2) + 1 = 1 :=
        ((he.moduliNodes_relabel c⁻¹ _).trans (he.moduliNodes_glueSep h hl (_, w.2))).symm.trans
          (hn.trans hyC.symm)
      constructor <;> omega
    rw [hL w'.1 w'.2, hL w.1 w.2] at hww'
    have := he.labelGlue_eq_of_notMem_boundary
      (x := ((M.relabel (g := g₁) s₁).hom w.1, w.2)) (.inl (Nat.succ_ne_zero _))
      (he.moduliNodes_eq_zero_iff.1 hnodes.1) (he.moduliNodes_eq_zero_iff.1 hnodes.2) hww'.symm
    exact Prod.ext (hinj _ (Prod.mk.inj this).1) (Prod.mk.inj this).2
  · intro w w' hw hww'
    obtain ⟨z, -, -, hn⟩ := hfree _ hw
    have hnodes : moduliNodes (e g₁ (n₁ + 1) w.1) = 0 ∧
        moduliNodes (e g₂ (n₂ + 1 + 1) ((M.relabel (g := g₂) s₂).hom w.2)) = 0 := by
      have : moduliNodes (e g₁ (n₁ + 1) w.1) +
          moduliNodes (e g₂ (n₂ + 1 + 1) ((M.relabel (g := g₂) s₂).hom w.2)) + 1 = 1 :=
        (he.moduliNodes_glueSep h hr (w.1, _)).symm.trans (hn.trans hyC.symm)
      constructor <;> omega
    rw [hR w'.1 w'.2, hR w.1 w.2] at hww'
    have := he.labelGlue_eq_of_notMem_boundary
      (x := (w.1, (M.relabel (g := g₂) s₂).hom w.2)) (.inl (Nat.succ_ne_zero _))
      (he.moduliNodes_eq_zero_iff.1 hnodes.1) (he.moduliNodes_eq_zero_iff.1 hnodes.2) hww'.symm
    exact Prod.ext (Prod.mk.inj this).1 (hinj _ (Prod.mk.inj this).2)
  · rintro x hx ⟨⟨w, hw⟩, w', hw'⟩
    obtain ⟨z, -, hxz, -⟩ := hfree x hx
    obtain ⟨a₁, b₁, V₁, h₁⟩ := he.exists_isSplitAt_of_labelGlue
      ((hL w.1 w.2).symm.trans hw ▸ hxz : IsPresentedIn M e (labelGlue M h l _) C.nodePairs _ univ)
    obtain ⟨a₂, b₂, V₂, h₂⟩ := he.exists_isSplitAt_of_labelGlue
      ((hR w'.1 w'.2).symm.trans hw' ▸ hxz :
        IsPresentedIn M e (labelGlue M h (blockLabel hr) _) C.nodePairs _ univ)
    let i₀ : Fin n₁ := ⟨0, by omega⟩
    have hz₁ : z ∈ V₁ := by simpa [hl₂] using h₁.fst.mark_mem (Fin.last n₁).castSucc
    have hi₁ : C.mark (Fin.castAdd n₂ i₀) ∈ V₁ := by
      simpa [hl₁] using h₁.fst.mark_mem i₀.castSucc.castSucc
    have hz₂ : z ∉ V₂ := by simpa [hr₃] using h₂.snd.mark_mem (Fin.last n₂).castSucc
    have hi₂ : C.mark (Fin.castAdd n₂ i₀) ∈ V₂ := by
      simpa [hr₁] using h₂.fst.mark_mem i₀.castSucc
    obtain ⟨q, hq⟩ := ncard_eq_one.1 ((ncard_nodePairs C).trans hyC.symm)
    have h₁q : s(a₁, b₁) = q := hq.subset h₁.pair_mem
    have h₂q : s(a₂, b₂) = q := hq.subset h₂.pair_mem
    rcases Sym2.eq_iff.1 (h₁q.trans h₂q.symm) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hz₂ (h₁.side_eq he h₂ ▸ hz₁)
    · rw [h₁.side_eq he h₂.symm] at hi₁
      exact hi₁.2 hi₂

/-- With the new point on the first curve, none of the values lies on the section at a mark of the
second. -/
theorem glueSepLeft_ne_sectionMap (hM : M.IsDeligneMumford) (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = m + 1) (i : Fin n₂) (pt : M.space 0 3)
    (p : M.space g₁ (n₁ + 2) × M.space g₂ (n₂ + 1)) (z : M.space g (m + 1)) :
    glueSepLeft M h h' p ≠ sectionMap M (Fin.cast h' (Fin.natAdd n₁ i)) pt z := fun hp => by
  obtain ⟨e, hr, hs, -, hsec⟩ := exists_moduliHomeomorph_sectionMap hM
  have hst := stable_of_nonempty_space hM g (m + 1) ⟨z⟩
  have hmem : relabelMap g (Fin.cycleIcc ⟨n₁, by omega⟩ (Fin.last (m + 1)))⁻¹
      (glueSepMap h (show n₁ + 1 + n₂ = m + 2 by omega)
        (relabelMap g₁ (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1))) (e g₁ (n₁ + 2) p.1),
          e g₂ (n₂ + 1) p.2)) ∈
      range (moduliSection g (Fin.cast h' (Fin.natAdd n₁ i)) (e 0 3 pt)) := by
    refine ⟨e g (m + 1) z, ?_⟩
    rw [← hsec, ← hp]
    show e g (m + 2) (M.relabel _ (M.glueSep (g₁ := g₁) (n₁ := n₁ + 1) (g₂ := g₂) (n₂ := n₂)
      (n := m + 2) h (by omega) (M.relabel _ p.1, p.2))) = _
    rw [hr, hs, hr]
  obtain ⟨A, hA⟩ := exists_mk_eq (e g₁ (n₁ + 2) p.1)
  obtain ⟨B, hB⟩ := exists_mk_eq (e g₂ (n₂ + 1) p.2)
  obtain ⟨A', k₁, p₁⟩ := exists_presented_relabelMap (isPresented_self A)
    (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))
  obtain ⟨G, k₂, p₂⟩ := exists_presented_glueSepMap p₁ (isPresented_self B) h
    (show n₁ + 1 + n₂ = m + 2 by omega)
  obtain ⟨R, k₃, p₃⟩ := exists_presented_relabelMap p₂
    (Fin.cycleIcc (⟨n₁, by omega⟩ : Fin (m + 2)) (Fin.last (m + 1)))⁻¹
  rw [← hA, ← hB, k₁, k₂, k₃, mk_mem_range_moduliSection_iff hst,
    hasSphereTail_iff_of_isPresented p₃] at hmem
  obtain ⟨hconn, -⟩ := hmem
  have hv := cycleIcc_apply_val (⟨n₁, by omega⟩ : Fin (m + 2)) (Fin.last (m + 1))
    (Fin.cast h' (Fin.natAdd n₁ i)).castSucc (Fin.castSucc_lt_last _)
  have hsub := (IsClopen.connectedComponent_subset
    ⟨isClosed_range_inl, isOpen_range_inl⟩ ?_) hconn
  swap
  · simp only [Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.symm_swap]
    rw [Fin.cycleIcc_of_last (Fin.le_last _),
      show finSumFinEquiv.symm (Fin.cast (show m + 2 = n₁ + 1 + n₂ by omega)
        (⟨n₁, by omega⟩ : Fin (m + 2))) = Sum.inl (Fin.last n₁) by
          rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp), Sum.elim_inl]
    exact mem_range_self _
  obtain ⟨u, hu⟩ := hsub
  simp only [Equiv.Perm.inv_def, Equiv.symm_symm] at hu
  rw [show finSumFinEquiv.symm (Fin.cast (show m + 2 = n₁ + 1 + n₂ by omega)
      (Fin.cycleIcc (⟨n₁, by omega⟩ : Fin (m + 2)) (Fin.last (m + 1))
        (Fin.cast h' (Fin.natAdd n₁ i)).castSucc)) = Sum.inr i by
      rw [Equiv.symm_apply_eq]; ext; simp at hv ⊢; omega, Sum.elim_inr] at hu
  exact Sum.inl_ne_inr hu

/-- With the new point on the second curve, none of the values lies on the section at a mark of
the first. -/
theorem glueSepRight_ne_sectionMap (hM : M.IsDeligneMumford) (h : g₁ + g₂ = g)
    (h' : n₁ + n₂ = m + 1) (i : Fin n₁) (pt : M.space 0 3)
    (p : M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 2)) (z : M.space g (m + 1)) :
    glueSepRight M h h' p ≠ sectionMap M (Fin.cast h' (Fin.castAdd n₂ i)) pt z := fun hp => by
  obtain ⟨e, hr, hs, -, hsec⟩ := exists_moduliHomeomorph_sectionMap hM
  have hst := stable_of_nonempty_space hM g (m + 1) ⟨z⟩
  have hmem : glueSepMap h (show n₁ + (n₂ + 1) = m + 2 by omega)
      (e g₁ (n₁ + 1) p.1,
        relabelMap g₂ (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))
          (e g₂ (n₂ + 2) p.2)) ∈
      range (moduliSection g (Fin.cast h' (Fin.castAdd n₂ i)) (e 0 3 pt)) := by
    refine ⟨e g (m + 1) z, ?_⟩
    rw [← hsec, ← hp]
    show e g (m + 2) (M.glueSep (g₁ := g₁) (n₁ := n₁) (g₂ := g₂) (n₂ := n₂ + 1)
      (n := m + 2) h (by omega) (p.1, M.relabel _ p.2)) = _
    rw [hs, hr]
  obtain ⟨A, hA⟩ := exists_mk_eq (e g₁ (n₁ + 1) p.1)
  obtain ⟨B, hB⟩ := exists_mk_eq (e g₂ (n₂ + 2) p.2)
  obtain ⟨B', k₁, p₁⟩ := exists_presented_relabelMap (isPresented_self B)
    (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))
  obtain ⟨R, k₂, p₂⟩ := exists_presented_glueSepMap (isPresented_self A) p₁ h
    (show n₁ + (n₂ + 1) = m + 2 by omega)
  rw [← hA, ← hB, k₁, k₂, mk_mem_range_moduliSection_iff hst,
    hasSphereTail_iff_of_isPresented p₂] at hmem
  obtain ⟨hconn, -⟩ := hmem
  have hsub := (IsClopen.connectedComponent_subset
    ⟨isClosed_range_inr, isOpen_range_inr⟩ ?_) hconn
  swap
  · simp only [Equiv.symm_swap]
    rw [show finSumFinEquiv.symm (Fin.cast (show m + 2 = n₁ + (n₂ + 1) by omega)
      (Fin.last (m + 1))) = Sum.inr (Fin.last n₂) by
        rw [Equiv.symm_apply_eq]; exact Fin.ext (by simp), Sum.elim_inr]
    exact mem_range_self _
  obtain ⟨u, hu⟩ := hsub
  simp only [] at hu
  rw [show finSumFinEquiv.symm (Fin.cast (show m + 2 = n₁ + (n₂ + 1) by omega)
    (Fin.cast h' (Fin.castAdd n₂ i)).castSucc) = Sum.inl i by
      rw [Equiv.symm_apply_eq]; ext; simp, Sum.elim_inl] at hu
  exact Sum.inl_ne_inr hu.symm

end StableMappingClass.Recon
