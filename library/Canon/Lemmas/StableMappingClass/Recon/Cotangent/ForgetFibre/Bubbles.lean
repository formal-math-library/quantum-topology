/-
Over a stable curve only finitely many classes have a contracted component.
-/
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionPreimage
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.ForgetFibre.Points
import Canon.Lemmas.StableMappingClass.Recon.Pinching.MovingPoint

/-!
# The contracted classes over a curve

Over the class of a stable curve the classes that are not classes of the curve with a further
point have a sphere glued at a marked point, so are values of the sections, or a sphere inserted
at a node; there is one for each mark and for each node, so finitely many.

## Main results

* `StableMappingClass.Recon.finite_contracted`: finiteness.
-/

open Set Function Topology StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {g n : ℕ}

/-- The pairs of a curve with a sphere inserted at a node. -/
abbrev bridgedPairs (C : StableNodalCurve g n) (B : StableNodalCurve 0 3) (k : Fin C.nodes) :
    Set (Sym2 (C.carrier ⊕ B.carrier)) :=
  Sym2.map Sum.inl '' (C.nodePairs \ {s((C.node k).1, (C.node k).2)}) ∪
    {s(Sum.inl (C.node k).1, Sum.inr (B.mark 0)), s(Sum.inl (C.node k).2, Sum.inr (B.mark 2))}

/-- The marks of a curve with a sphere inserted at a node. -/
abbrev bridgedMarks (C : StableNodalCurve g n) (B : StableNodalCurve 0 3) :
    Fin (n + 1) → C.carrier ⊕ B.carrier :=
  Fin.snoc (fun j => Sum.inl (C.mark j)) (Sum.inr (B.mark 1))

/-- **A contracted component between two branches** is a sphere inserted at a node. -/
theorem exists_isPresented_bridge {C : StableNodalCurve g n} {D : StableNodalCurve g (n + 1)}
    {B : StableNodalCurve 0 3} {φ : C.carrier → D.carrier}
    (hφd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hφ : IsOpenEmbedding φ)
    (hgen : Surface.genus (connectedComponent (D.mark (Fin.last n))) = 0)
    (hr : range φ = (connectedComponent (D.mark (Fin.last n)))ᶜ)
    (hn : Sym2.map φ '' C.nodePairs =
      stabilisedPairs D (connectedComponent (D.mark (Fin.last n))))
    (hm : ∀ j, φ (C.mark j) = D.mark (Fin.castSucc j)) {a b r q : D.carrier}
    (hS : otherSpecial D = {r, q}) (hrq : q ≠ r) (hrb : r ∈ D.branchSet) (hqb : q ∈ D.branchSet)
    (har : s(a, r) ∈ D.nodePairs) (hbq : s(b, q) ∈ D.nodePairs)
    (haP : a ∉ connectedComponent (D.mark (Fin.last n)))
    (hbP : b ∉ connectedComponent (D.mark (Fin.last n))) :
    ∃ k, IsPresented D (bridgedPairs C B k) (bridgedMarks C B) := by
  classical
  set P := connectedComponent (D.mark (Fin.last n)) with hP
  have hPc : IsClopen P := isClopen_component D _
  have hrP : r ∈ P := (hS.symm.subset (mem_insert r _) : r ∈ otherSpecial D).2
  have hqP : q ∈ P := (hS.symm.subset (mem_insert_of_mem _ rfl) : q ∈ otherSpecial D).2
  have hPbr : ∀ p ∈ P, p ∈ D.branchSet → p = r ∨ p = q := fun p hp hpb =>
    hS.subset (show p ∈ otherSpecial D from ⟨Or.inr hpb, hp⟩)
  -- the new pair is the image of a node
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hn.superset
    (show s(a, b) ∈ stabilisedPairs D P from
      Or.inr ⟨a, b, r, q, hrP, hqP, hrq.symm, haP, hbP, har, hbq, rfl⟩)
  rw [Sym2.map_mk] at hk
  obtain ⟨p₁, p₂, hp₁, hp₂, h₁, h₂, hset⟩ : ∃ p₁ p₂, p₁ ∈ P ∧ p₂ ∈ P ∧
      s(φ (C.node k).1, p₁) ∈ D.nodePairs ∧ s(φ (C.node k).2, p₂) ∈ D.nodePairs ∧
      ({p₁, p₂} : Set D.carrier) = {r, q} := by
    rcases Sym2.eq_iff.1 hk with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2]
    exacts [⟨r, q, hrP, hqP, har, hbq, rfl⟩, ⟨q, r, hqP, hrP, hbq, har, pair_comm q r⟩]
  have hne : p₁ ≠ p₂ := fun he => hrq <| by
    subst he
    rw [pair_eq_pair_iff] at hset
    rcases hset with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [← h, ← h']
  have hb₁ : p₁ ∈ D.branchSet := mem_branchSet_iff.2 ⟨_, h₁, Sym2.mem_mk_right _ _⟩
  have hb₂ : p₂ ∈ D.branchSet := mem_branchSet_iff.2 ⟨_, h₂, Sym2.mem_mk_right _ _⟩
  -- the sphere
  let U : TopologicalSpace.Opens D.carrier := ⟨P, hPc.isOpen⟩
  have : CompactSpace U :=
    have := D.compactSpace
    isCompact_iff_compactSpace.1 hPc.isClosed.isCompact
  have : ConnectedSpace U := Subtype.connectedSpace isConnected_connectedComponent
  let mU : Fin 3 → U := ![⟨p₁, hp₁⟩, ⟨_, mem_connectedComponent⟩, ⟨p₂, hp₂⟩]
  have hmU : Injective mU := by
    have h01 : p₁ ≠ D.mark (Fin.last n) := fun he => mark_notMem_branchSet D _ (he ▸ hb₁)
    have h21 : p₂ ≠ D.mark (Fin.last n) := fun he => mark_notMem_branchSet D _ (he ▸ hb₂)
    intro u v huv
    have := congrArg Subtype.val huv
    fin_cases u <;> fin_cases v
    exacts [rfl, absurd this h01, absurd this hne, absurd this.symm h01, rfl,
      absurd this.symm h21, absurd this.symm hne, absurd this h21, rfl]
  obtain ⟨hsU, hcU⟩ := sum_genus_of_connected (X := U)
  obtain ⟨T, t, htP, htm⟩ := exists_stableNodalCurve (g := 0) (n := 3) (X := U) ∅ finite_empty
    (fun z hz => hz.elim) (fun z hz => hz.elim) mU hmU (fun _ z hz => hz.elim)
    (fun F hF _ x y => PreconnectedSpace.constant inferInstance hF)
    (by rw [hsU, hcU, show Surface.genus U = 0 from hgen, ncard_empty])
    (fun x => by
      rw [PreconnectedSpace.connectedComponent_eq_univ, inter_univ]
      simp only [mem_empty_iff_false, false_and, exists_false, ofPred_false, union_empty]
      rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hmU, Nat.card_fin]
      omega)
  have := subsingleton_moduli_zero_three
  obtain ⟨c, -, hcm⟩ := mk_eq_mk_iff.1
    (Subsingleton.elim (StableNodalCurve.Moduli.mk B) (StableNodalCurve.Moduli.mk T))
  let κ := biholTrans c (biholSymm t)
  have hκ : ∀ l, κ.toEquiv (B.mark l) = mU l := fun l => by
    show t.toEquiv.symm (c.toEquiv (B.mark l)) = _
    rw [← hcm, htm, Equiv.symm_apply_apply]
  have hout : ∀ x, φ x ∉ P := fun x => (Set.ext_iff.1 hr _).1 (mem_range_self x)
  let ι : B.carrier → D.carrier := fun y => (κ.toEquiv y : D.carrier)
  have hι : IsOpenEmbedding ι :=
    U.isOpen.isOpenEmbedding_subtypeVal.comp (biholHomeomorph κ).isOpenEmbedding
  have hιd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ι :=
    ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero).comp κ.mdifferentiable_toFun
  have hbij : Bijective (Sum.elim φ ι) := by
    refine ⟨hφ.injective.sumElim hι.injective fun x y hxy => hout x (hxy ▸ (κ.toEquiv y).2),
      fun z => ?_⟩
    by_cases hz : z ∈ P
    · exact ⟨Sum.inr (κ.toEquiv.symm ⟨z, hz⟩), by simp [ι]⟩
    · obtain ⟨x, rfl⟩ : z ∈ range φ := (Set.ext_iff.1 hr z).2 hz
      exact ⟨Sum.inl x, rfl⟩
  obtain ⟨f, hf⟩ := exists_biholomorph_of_bijective (mdifferentiable_sumElim hφd hιd)
    (.of_continuous_injective_isOpenMap (hφ.continuous.sumElim hι.continuous) hbij.1
      (hφ.isOpenMap.sumElim hι.isOpenMap)) hbij
  have hold : Sym2.map φ '' (C.nodePairs \ {s((C.node k).1, (C.node k).2)}) =
      {z ∈ D.nodePairs | ∀ p ∈ z, p ∉ P} := by
    rw [image_sdiff (Sym2.map.injective hφ.injective), hn, image_singleton, Sym2.map_mk, hk]
    refine Subset.antisymm ?_ fun z hz => ⟨Or.inl hz, fun hzs => hbP ?_⟩
    · rintro z ⟨hz | ⟨a', b', p, p', hp, hp', hpp, -, -, hap, hbp, rfl⟩, hne'⟩
      · exact hz
      · refine absurd ?_ hne'
        rcases hPbr p hp (mem_branchSet_iff.2 ⟨_, hap, Sym2.mem_mk_right _ _⟩) with rfl | rfl <;>
          rcases hPbr p' hp' (mem_branchSet_iff.2 ⟨_, hbp, Sym2.mem_mk_right _ _⟩) with rfl | rfl
        · exact absurd rfl hpp
        · rw [eq_of_pairs hap har, eq_of_pairs hbp hbq]; rfl
        · rw [eq_of_pairs hap hbq, eq_of_pairs hbp har, Sym2.eq_swap]; rfl
        · exact absurd rfl hpp
    · rw [mem_singleton_iff.1 hzs] at hz
      have := eq_of_mem_nodePairs hz.1 har (Sym2.mem_mk_left a b) (Sym2.mem_mk_left a r)
      rwa [Sym2.congr_right.1 this]
  have htouch : {z ∈ D.nodePairs | ∀ p ∈ z, p ∉ P} ∪
      {s(φ (C.node k).1, p₁), s(φ (C.node k).2, p₂)} = D.nodePairs := by
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro z (hz | rfl | rfl)
      exacts [hz.1, h₁, h₂]
    · by_cases hzP : ∀ p ∈ z, p ∉ P
      · exact Or.inl ⟨hz, hzP⟩
      push Not at hzP
      obtain ⟨p, hpz, hpP⟩ := hzP
      rcases (hset ▸ (hPbr p hpP (mem_branchSet_iff.2 ⟨z, hz, hpz⟩) : p ∈ ({r, q} : Set _))
        : p ∈ ({p₁, p₂} : Set _)) with rfl | rfl
      · exact Or.inr (Or.inl (eq_of_mem_nodePairs hz h₁ hpz (Sym2.mem_mk_right _ _)))
      · exact Or.inr (Or.inr (eq_of_mem_nodePairs hz h₂ hpz (Sym2.mem_mk_right _ _)))
  refine ⟨k, f, ?_, fun j => ?_⟩
  · refine Eq.trans ?_ htouch
    rw [← hold, image_union, image_pair, ← image_comp]
    simp only [comp_def, Sym2.map_map, Sym2.map_mk, hf, Sum.elim_inl, Sum.elim_inr, ι, hκ, mU,
      Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · rw [hf]
    induction j using Fin.lastCases with
    | last => simp only [bridgedMarks, Fin.snoc_last, Sum.elim_inr, ι, hκ]; rfl
    | cast j => simp only [bridgedMarks, Fin.snoc_castSucc, Sum.elim_inl, hm]

/-- **Finiteness**: over a curve only finitely many classes are no classes of a further point. -/
theorem finite_contracted (h : 2 < 2 * g + n) (C : StableNodalCurve g n) :
    ({z | forgetClass h z = .mk C} \ range (freeClass C)).Finite := by
  classical
  obtain ⟨B, -⟩ := exists_threePointedSphere
  let bridged : Fin C.nodes → Set (StableNodalCurve.Moduli g (n + 1)) := fun k =>
    {z | ∃ D, IsPresented D (bridgedPairs C B k) (bridgedMarks C B) ∧ .mk D = z}
  have hbr : ∀ k, (bridged k).Subsingleton := by
    rintro k z ⟨D, hD, rfl⟩ z' ⟨D', hD', rfl⟩
    exact hD.mk_eq hD' rfl fun _ => rfl
  let tails : Fin n → Set (StableNodalCurve.Moduli g (n + 1)) := fun j =>
    {z | forgetClass h z = .mk C ∧ ∃ D, .mk D = z ∧
      HasSphereTail D.nodePairs D.mark j.castSucc (Fin.last n)}
  have htl : ∀ j, (tails j).Subsingleton := by
    intro j
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := j.2; omega⟩
    rintro z ⟨hz, D, rfl, hD⟩ z' ⟨hz', D', rfl, hD'⟩
    obtain ⟨x, hx⟩ := (mk_mem_range_moduliSection_iff h j (.mk B) D).2 hD
    obtain ⟨x', hx'⟩ := (mk_mem_range_moduliSection_iff h j (.mk B) D').2 hD'
    rw [← hx, forgetClass_moduliSection] at hz
    rw [← hx', forgetClass_moduliSection] at hz'
    rw [← hx, ← hx', hz, hz']
  refine ((finite_iUnion fun k => (hbr k).finite).union
    (finite_iUnion fun j => (htl j).finite)).subset ?_
  rintro z ⟨hz, hzf⟩
  obtain ⟨D, rfl⟩ := exists_mk_eq z
  obtain ⟨hgen, hcard⟩ := (eq_freeClass_or_contracted h hz).resolve_left
    fun ⟨x, hx⟩ => hzf ⟨x, hx⟩
  obtain ⟨a, r, hrS, hrb, har, haP, q, hqr, hS, ⟨j, rfl⟩ | ⟨hqb, b, hbq, -, hbP⟩⟩ :=
    exists_pair_data h hgen hcard
  · refine Or.inr (mem_iUnion.2 ⟨j, hz, D, rfl, ?_, hgen, ?_⟩)
    · exact (hS.symm.subset (mem_insert_of_mem _ rfl) :
        D.mark j.castSucc ∈ otherSpecial D).2
    · rw [show specialPoints D.nodePairs D.mark = range D.mark ∪ D.branchSet from
        congrArg (range D.mark ∪ ·) (Set.ext fun y => mem_branchSet_iff.symm), ncard_special_eq,
        hcard]
  refine Or.inl ?_
  obtain ⟨A, hA⟩ := exists_isStabilisation h D
  have hCA : Isomorphic C A := mk_eq_mk_iff.1 (hz.symm.trans (forgetClass_eq h hA))
  obtain ⟨c, hcn, hcm⟩ := hCA
  obtain ⟨i, hid, hio, ⟨hs, hn, hm⟩ | ⟨P, rfl, -, -, hr, hn, hm⟩⟩ := hA
  · refine absurd ?_ (not_contracted_of_surjective hio hs hn hm hgen)
    rw [ncard_special_eq, hcard]
  have hcs : Surjective c.toEquiv := c.toEquiv.surjective
  refine mem_iUnion.2 (Exists.imp (fun k hk => ⟨D, hk, rfl⟩)
    (exists_isPresented_bridge (φ := i ∘ c.toEquiv) (hid.comp c.mdifferentiable_toFun)
      (hio.comp (biholHomeomorph c).isOpenEmbedding) hgen ?_ ?_ (fun j => ?_) hS hqr hrb hqb har
      hbq haP hbP))
  · rw [range_comp, hcs.range_eq, image_univ, hr]
  · refine Eq.trans ?_ hn
    rw [← hcn, ← image_comp]
    exact image_congr' fun w => (Sym2.map_map _).symm
  · obtain ⟨-, he⟩ | ⟨hjP, -⟩ := hm j
    · rw [comp_apply, ← hcm, he]
    · rcases hS.subset (show D.mark j.castSucc ∈ otherSpecial D from ⟨Or.inl ⟨j, rfl⟩, hjP⟩)
        with he | he
      · exact absurd (he ▸ hrb) (mark_notMem_branchSet D _)
      · exact absurd ((mem_singleton_iff.1 he) ▸ hqb) (mark_notMem_branchSet D _)

end StableMappingClass.Recon
