import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Equivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Forget

/-!
# The map that a chain map induces in homology

A chain map relative to the outside, of the parity that changes the parity of Seifert circles as
the diagrams do, induces exactly one graded map. Composites induce composites, homotopic maps
induce the same map and an equivalence induces bijections.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

variable {D D' D'' : LinkDiagram} {n : ℕ}

/-- A chain of one parity and degrees that is a boundary is one of such a chain. -/
lemma mem_factorizationBoundaries_of_mem_range {i j : ℤ} {w : CubeChain D}
    (hw : w ∈ cubePart n D (resolutionParity D) i j)
    (h : w ∈ LinearMap.range (factorizationDifferential n D)) :
    w ∈ factorizationBoundaries n D i j := by
  classical
  obtain ⟨u, rfl⟩ := h
  have hu : ∀ s, ∃ x, ((resolutionHeight D s ≠ i → x = 0) ∧ x ∈ resolutionPart D n s
      (resolutionParity D + 1) (j - (n + 1) - resolutionShift n D s)) ∧
      resolutionDifferential D n s x = factorizationDifferential n D u s := fun s => by
    by_cases hi : resolutionHeight D s = i
    swap
    · exact ⟨0, ⟨fun _ => rfl, zero_mem _⟩, by rw [map_zero, (hw s).1 hi]⟩
    obtain ⟨x, hx, hxu⟩ := mem_resolutionBoundaries_of_mem_range (hw s).2 ⟨u s, rfl⟩
    exact ⟨x, ⟨fun h => absurd hi h, by
      rwa [show j - (n + 1) - resolutionShift n D s = j - resolutionShift n D s - (n + 1) by ring]⟩,
      hxu⟩
  choose x hx hxu using hu
  exact ⟨x, fun s => ⟨(hx s).1, (hx s).2⟩, funext hxu⟩

/-- A chain that differs from the image of a cycle of the factorizations by a boundary is a
coboundary. -/
lemma mem_complexBoundaries_of_sub {i j : ℤ} {x z : CubeChain D}
    (hx : x ∈ cubePart n D (resolutionParity D) i j) (hz : z ∈ factorizationCycles n D (i - 1) j)
    (h : x - linkCubeDifferential n D z ∈ LinearMap.range (factorizationDifferential n D)) :
    x ∈ complexBoundaries n D i j := by
  have hz' : linkCubeDifferential n D z ∈ cubePart n D (resolutionParity D) i j := by
    simpa using linkCubeDifferential_mem_part hz.1
  refine Submodule.mem_sup.2 ⟨_, mem_factorizationBoundaries_of_mem_range (sub_mem hx hz') h,
    _, ⟨z, hz, rfl⟩, sub_add_cancel _ _⟩

namespace LinkMarking

variable (μ : LinkMarking D) (hμ : ∀ k, 0 < μ.circleMarks k) (n : ℕ)

/-- The chain is one over the cocycle `w` that may serve to compute an induced map. -/
def IsCycleOver (i j : ℤ) (v : μ.Chain) (w : CubeChain D) : Prop :=
  v ∈ μ.part n (resolutionParity D) i j ∧ μ.forget hμ v = w ∧ μ.totalDifferential n v = 0 ∧
    μ.edgeDifferential n v ∈ LinearMap.range (μ.totalDifferential n)

lemma exists_isCycleOver {i j : ℤ} (w : complexCycles n D i j) :
    ∃ v, μ.IsCycleOver hμ n i j v w := by
  obtain ⟨⟨hpart, hker⟩, hedge⟩ := w.2
  obtain ⟨v, hv, hvw, hv0⟩ := μ.exists_forget_eq hμ n hpart hker
  refine ⟨v, hv, hvw, hv0, μ.mem_range_of_forget_mem_range hμ n ?_ ?_⟩
  · rw [μ.totalDifferential_edgeDifferential_comm, hv0, map_zero]
  · obtain ⟨u, -, hu⟩ := hedge
    exact ⟨u, by rw [μ.forget_edgeDifferential_eq, hvw]; exact hu⟩

variable {μ hμ n} in
lemma IsCycleOver.sub {i j : ℤ} {v v' : μ.Chain} {w w' : CubeChain D}
    (h : μ.IsCycleOver hμ n i j v w) (h' : μ.IsCycleOver hμ n i j v' w') :
    μ.IsCycleOver hμ n i j (v - v') (w - w') := by
  refine ⟨?_, by rw [map_sub, h.2.1, h'.2.1], by rw [map_sub, h.2.2.1, h'.2.2.1, sub_zero],
    by rw [map_sub]; exact sub_mem h.2.2.2 h'.2.2.2⟩
  intro s S a b hne
  by_cases h₁ : ((v s S).coeff a).coeff b = 0
  · refine h'.1 s S a b fun h₂ => hne ?_
    show ((v s S - v' s S).coeff a).coeff b = 0
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, h₁, h₂, sub_zero]
  · exact h.1 s S a b h₁

variable {μ hμ n} in
lemma IsCycleOver.add {i j : ℤ} {v v' : μ.Chain} {w w' : CubeChain D}
    (h : μ.IsCycleOver hμ n i j v w) (h' : μ.IsCycleOver hμ n i j v' w') :
    μ.IsCycleOver hμ n i j (v + v') (w + w') := by
  refine ⟨?_, by rw [map_add, h.2.1, h'.2.1], by rw [map_add, h.2.2.1, h'.2.2.1, add_zero],
    by rw [map_add]; exact add_mem h.2.2.2 h'.2.2.2⟩
  intro s S a b hne
  by_cases h₁ : ((v s S).coeff a).coeff b = 0
  · refine h'.1 s S a b fun h₂ => hne ?_
    show ((v s S + v' s S).coeff a).coeff b = 0
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, h₁, h₂, add_zero]
  · exact h.1 s S a b h₁

variable {μ hμ n} in
lemma IsCycleOver.smul {i j : ℤ} {v : μ.Chain} {w : CubeChain D}
    (h : μ.IsCycleOver hμ n i j v w) (r : ℚ) : μ.IsCycleOver hμ n i j (r • v) (r • w) := by
  refine ⟨?_, by rw [map_smul, h.2.1], by rw [map_smul, h.2.2.1, smul_zero],
    by rw [map_smul]; exact Submodule.smul_mem _ r h.2.2.2⟩
  intro s S a b hne
  refine h.1 s S a b fun h₀ => hne ?_
  show ((r • v s S).coeff a).coeff b = 0
  rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, h₀, smul_zero]

end LinkMarking

namespace DiagramMatching

variable {L : DiagramMatching D D'} {L' : DiagramMatching D' D''} {p p' : ZMod 2} {q q' : ℤ}
  {f g : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} {i j : ℤ}

/-- Undo a sign on both sides. -/
private lemma smul_neg_one_pow_smul {V : Type*} [AddCommGroup V] [Module ℚ V] (p : ZMod 2)
    (x : V) : (-1 : ℚ) ^ p.val • (-1 : ℚ) ^ p.val • x = x := by
  rw [smul_smul, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_smul]

/-- A chain map sends boundaries of the factorizations to boundaries. -/
lemma IsChainMap.apply_totalDifferential (hf : L.IsChainMap n p q f) (u : L.marking.Chain) :
    f (L.marking.totalDifferential n u) =
      L.marking'.totalDifferential n ((-1 : ℚ) ^ p.val • f u) := by
  have h : L.marking'.totalDifferential n (f u) =
      (-1 : ℚ) ^ p.val • f (L.marking.totalDifferential n u) := LinearMap.congr_fun hf.2.2.1 u
  rw [map_smul, h]
  exact (smul_neg_one_pow_smul (V := L.marking'.Chain) p _).symm

lemma IsChainMap.apply_part (hf : L.IsChainMap n p q f)
    (hp : resolutionParity D + p = resolutionParity D') {v : L.marking.Chain}
    (hv : v ∈ L.marking.part n (resolutionParity D) i j) :
    f v ∈ L.marking'.part n (resolutionParity D') i (j + q) := by
  have h := hf.2.1 _ _ _ hv
  rwa [hp, add_zero] at h

/-- A chain map sends a cycle over a cocycle to one over a cocycle. -/
lemma IsChainMap.isCycleOver (hf : L.IsChainMap n p q f)
    (hp : resolutionParity D + p = resolutionParity D') {v : L.marking.Chain} {w : CubeChain D}
    (hv : L.marking.IsCycleOver L.circleMarks_pos n i j v w) :
    L.marking'.IsCycleOver L.circleMarks_pos' n i (j + q) (f v)
      (L.marking'.forget L.circleMarks_pos' (f v)) := by
  obtain ⟨hpart, -, hv0, u, hu⟩ := hv
  obtain ⟨-, -, hD, K, -, -, hK⟩ := id hf
  have hfv : L.marking'.totalDifferential n (f v) = 0 :=
    (LinearMap.congr_fun hD v).trans
      (show (-1 : ℚ) ^ p.val • f (L.marking.totalDifferential n v) = 0 by
        rw [hv0, map_zero, smul_zero])
  refine ⟨IsChainMap.apply_part hf hp hpart, rfl, hfv, ?_⟩
  have e : L.marking'.edgeDifferential n (f v) - f (L.marking.edgeDifferential n v) =
      L.marking'.totalDifferential n (K v) +
        (-1 : ℚ) ^ p.val • K (L.marking.totalDifferential n v) := LinearMap.congr_fun hK v
  rw [hv0, map_zero, smul_zero, add_zero, ← hu, IsChainMap.apply_totalDifferential hf u] at e
  rw [sub_eq_iff_eq_add.1 e, ← map_add]
  exact ⟨_, rfl⟩

/-- The image of a cycle over a cocycle lies over a cocycle. -/
lemma IsChainMap.forget_mem_complexCycles (hf : L.IsChainMap n p q f)
    (hp : resolutionParity D + p = resolutionParity D') {v : L.marking.Chain} {w : CubeChain D}
    (hv : L.marking.IsCycleOver L.circleMarks_pos n i j v w) :
    L.marking'.forget L.circleMarks_pos' (f v) ∈ complexCycles n D' i (j + q) := by
  obtain ⟨hpart, -, h0, u, hu⟩ := hf.isCycleOver hp hv
  set F := L.marking'.forget L.circleMarks_pos'
  have hF : F (f v) ∈ cubePart n D' (resolutionParity D') i (j + q) :=
    L.marking'.forget_mem_cubePart L.circleMarks_pos' n hpart
  refine ⟨⟨hF, ?_⟩, mem_factorizationBoundaries_of_mem_range
    (linkCubeDifferential_mem_part hF) ⟨F u, ?_⟩⟩
  · show factorizationDifferential n D' (F (f v)) = 0
    rw [← LinkMarking.forget_totalDifferential_eq, h0, map_zero]
  · rw [← LinkMarking.forget_totalDifferential_eq, hu, LinkMarking.forget_edgeDifferential_eq]

/-- The image of a cycle over a coboundary lies over a coboundary. -/
lemma IsChainMap.forget_mem_complexBoundaries (hf : L.IsChainMap n p q f)
    (hp : resolutionParity D + p = resolutionParity D') {v : L.marking.Chain} {w : CubeChain D}
    (hv : L.marking.IsCycleOver L.circleMarks_pos n i j v w)
    (hw : w ∈ complexBoundaries n D i j) :
    L.marking'.forget L.circleMarks_pos' (f v) ∈ complexBoundaries n D' i (j + q) := by
  obtain ⟨a, ⟨x, -, hx⟩, b, ⟨z, hz, hb⟩, rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨z', hz', hzz, hz0⟩ := L.marking.exists_forget_eq L.circleMarks_pos n hz.1 hz.2
  obtain ⟨u, hu⟩ := L.marking.mem_range_of_forget_mem_range L.circleMarks_pos n
    (v := v - L.marking.edgeDifferential n z')
    (by rw [map_sub, L.marking.totalDifferential_edgeDifferential_comm, hz0, map_zero,
      hv.2.2.1, sub_zero])
    ⟨x, by rw [map_sub, hv.2.1, LinkMarking.forget_edgeDifferential_eq, hzz, hb,
      add_sub_cancel_right, hx]⟩
  obtain ⟨-, -, hD, K, -, -, hK⟩ := id hf
  have e : L.marking'.edgeDifferential n (f z') - f (L.marking.edgeDifferential n z') =
      L.marking'.totalDifferential n (K z') +
        (-1 : ℚ) ^ p.val • K (L.marking.totalDifferential n z') := LinearMap.congr_fun hK z'
  rw [hz0, map_zero, smul_zero, add_zero] at e
  set F := L.marking'.forget L.circleMarks_pos'
  refine mem_complexBoundaries_of_sub (z := F (f z'))
    (L.marking'.forget_mem_cubePart L.circleMarks_pos' n (hf.apply_part hp hv.1))
    ⟨L.marking'.forget_mem_cubePart L.circleMarks_pos' n (hf.apply_part hp hz'), ?_⟩
    ⟨F ((-1 : ℚ) ^ p.val • f u - K z'), ?_⟩
  · show factorizationDifferential n D' (F (f z')) = 0
    rw [← LinkMarking.forget_totalDifferential_eq,
      show L.marking'.totalDifferential n (f z') = _ from LinearMap.congr_fun hD z']
    show F ((-1 : ℚ) ^ p.val • f (L.marking.totalDifferential n z')) = 0
    rw [hz0, map_zero, smul_zero, map_zero]
  · rw [← LinkMarking.forget_totalDifferential_eq, ← LinkMarking.forget_edgeDifferential_eq,
      ← map_sub]
    congr 1
    rw [map_sub, ← hf.apply_totalDifferential, ← e, hu, map_sub]
    abel

/-- A null map sends a cycle over a cocycle to one over a coboundary. -/
lemma IsNullHomotopic.forget_mem_complexBoundaries (hf : L.IsNullHomotopic n p q f)
    (hf' : L.IsChainMap n p q f) (hp : resolutionParity D + p = resolutionParity D')
    {v : L.marking.Chain} {w : CubeChain D}
    (hv : L.marking.IsCycleOver L.circleMarks_pos n i j v w) :
    L.marking'.forget L.circleMarks_pos' (f v) ∈ complexBoundaries n D' i (j + q) := by
  obtain ⟨h, K, -, h₂, h₃, -, -, he⟩ := hf
  obtain ⟨hpart, -, hv0, u, hu⟩ := hv
  have e : f v = L.marking'.edgeDifferential n (h v) + h (L.marking.edgeDifferential n v) +
      (L.marking'.totalDifferential n (K v) +
        (-1 : ℚ) ^ p.val • K (L.marking.totalDifferential n v)) := LinearMap.congr_fun he v
  have hh : ∀ x, h (L.marking.totalDifferential n x) =
      L.marking'.totalDifferential n ((-1 : ℚ) ^ p.val • h x) := fun x => by
    rw [map_smul, show L.marking'.totalDifferential n (h x) =
      (-1 : ℚ) ^ p.val • h (L.marking.totalDifferential n x) from LinearMap.congr_fun h₃ x]
    exact (smul_neg_one_pow_smul (V := L.marking'.Chain) p _).symm
  rw [hv0, map_zero, smul_zero, add_zero, ← hu, hh] at e
  set F := L.marking'.forget L.circleMarks_pos'
  have hhv := h₂ _ _ _ hpart
  rw [hp, ← sub_eq_add_neg] at hhv
  refine mem_complexBoundaries_of_sub (z := F (h v))
    (L.marking'.forget_mem_cubePart L.circleMarks_pos' n (hf'.apply_part hp hpart))
    ⟨L.marking'.forget_mem_cubePart L.circleMarks_pos' n hhv, ?_⟩
    ⟨F ((-1 : ℚ) ^ p.val • h u + K v), ?_⟩
  · show factorizationDifferential n D' (F (h v)) = 0
    have hD0 : L.marking'.totalDifferential n ((-1 : ℚ) ^ p.val • h v) = 0 := by
      rw [← hh, hv0, map_zero]
    rw [map_smul] at hD0
    rw [← LinkMarking.forget_totalDifferential_eq,
      (smul_eq_zero.1 hD0).resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)), map_zero]
  · rw [← LinkMarking.forget_totalDifferential_eq, ← LinkMarking.forget_edgeDifferential_eq,
      ← map_sub]
    congr 1
    rw [e, map_add]
    abel

/-- The image of the class of a cocycle is read off any cycle over it. -/
theorem Induces.apply_eq {φ : GradedMap n D D'} (hφ : L.Induces n q f φ)
    (hf : L.IsChainMap n p q f) (hp : resolutionParity D + p = resolutionParity D')
    (w : complexCycles n D i j) {v : L.marking.Chain}
    (hv : L.marking.IsCycleOver L.circleMarks_pos n i j v w) :
    φ i j (j + q) (Submodule.Quotient.mk w) =
      Submodule.Quotient.mk (⟨_, hf.forget_mem_complexCycles hp hv⟩ :
        complexCycles n D' i (j + q)) := by
  obtain ⟨v', hv', hvw, hv0, hve, h, hφw⟩ := hφ.2 i j w
  refine hφw.trans ((Submodule.Quotient.eq _).2 ?_)
  show L.marking'.forget _ (f v') - L.marking'.forget _ (f v) ∈ complexBoundaries n D' i (j + q)
  rw [← map_sub, ← map_sub]
  refine hf.forget_mem_complexBoundaries hp
    (LinkMarking.IsCycleOver.sub ⟨hv', hvw, hv0, hve⟩ hv) ?_
  rw [sub_self]
  exact zero_mem _

/-- A chain map induces a graded map. -/
theorem IsChainMap.exists_induces (hf : L.IsChainMap n p q f)
    (hp : resolutionParity D + p = resolutionParity D') :
    ∃ φ, L.Induces n q f φ := by
  classical
  choose lift hlift using fun i j (w : complexCycles n D i j) =>
    L.marking.exists_isCycleOver L.circleMarks_pos n w
  let value : ∀ i j, complexCycles n D i j → khovanovRozanskyHomology n D' i (j + q) :=
    fun i j w => Submodule.Quotient.mk
      (⟨_, hf.forget_mem_complexCycles hp (hlift i j w)⟩ : complexCycles n D' i (j + q))
  have hvalue : ∀ i j (w : complexCycles n D i j) v
      (hv : L.marking.IsCycleOver L.circleMarks_pos n i j v w),
      value i j w = Submodule.Quotient.mk
        (⟨_, hf.forget_mem_complexCycles hp hv⟩ : complexCycles n D' i (j + q)) := by
    intro i j w v hv
    refine (Submodule.Quotient.eq _).2 ?_
    show L.marking'.forget _ (f _) - L.marking'.forget _ (f v) ∈ complexBoundaries n D' i (j + q)
    rw [← map_sub, ← map_sub]
    refine hf.forget_mem_complexBoundaries hp ((hlift i j w).sub hv) ?_
    rw [sub_self]
    exact zero_mem _
  let lin : ∀ i j, complexCycles n D i j →ₗ[ℚ] khovanovRozanskyHomology n D' i (j + q) :=
    fun i j =>
    { toFun := value i j
      map_add' := fun w w' => by
        refine (hvalue i j (w + w') _ ((hlift i j w).add (hlift i j w'))).trans ?_
        exact congrArg Submodule.Quotient.mk (Subtype.ext
          (show L.marking'.forget _ (f (_ + _)) = _ by rw [map_add, map_add]; rfl))
      map_smul' := fun r w => by
        refine (hvalue i j (r • w) _ ((hlift i j w).smul r)).trans ?_
        exact congrArg Submodule.Quotient.mk (Subtype.ext
          (show L.marking'.forget _ (f (_ • _)) = _ by rw [map_smul, map_smul]; rfl)) }
  refine ⟨⟨q, fun i j j' => if h : j' = j + q then h ▸ Submodule.liftQ _ (lin i j)
      (fun w hw => (Submodule.Quotient.mk_eq_zero _).2
        (hf.forget_mem_complexBoundaries hp (hlift i j w) hw)) else 0,
    fun i j j' h => dif_neg h⟩, rfl, fun i j w => ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hlift i j w
  refine ⟨lift i j w, h₁, h₂, h₃, h₄, hf.forget_mem_complexCycles hp (hlift i j w), ?_⟩
  show (dite (j + q = j + q) _ _ : _ →ₗ[ℚ] khovanovRozanskyHomology n D' i (j + q)) _ = _
  rw [dif_pos rfl]
  rfl

/-- A chain map induces at most one graded map. -/
theorem Induces.eq {φ ψ : GradedMap n D D'} (hφ : L.Induces n q f φ) (hψ : L.Induces n q f ψ)
    (hf : L.IsChainMap n p q f) (hp : resolutionParity D + p = resolutionParity D') : φ = ψ := by
  refine GradedMap.ext (hφ.1.trans hψ.1.symm) (funext fun i => funext fun j => funext fun j' => ?_)
  by_cases hj : j' = j + q
  · subst hj
    refine Submodule.linearMap_qext _ (LinearMap.ext fun w => ?_)
    obtain ⟨v, hv⟩ := L.marking.exists_isCycleOver L.circleMarks_pos n w
    exact (hφ.apply_eq hf hp w hv).trans (hψ.apply_eq hf hp w hv).symm
  · rw [φ.component_eq_zero i j j' (hφ.1 ▸ hj), ψ.component_eq_zero i j j' (hψ.1 ▸ hj)]

/-- Multiples induce multiples. -/
theorem Induces.smul {φ : GradedMap n D D'} (hφ : L.Induces n q f φ) (r : ℚ) :
    L.Induces n q (r • f) (r • φ) := by
  refine ⟨hφ.1, fun i j w => ?_⟩
  obtain ⟨v, h₁, h₂, h₃, h₄, h, hw⟩ := hφ.2 i j w
  refine ⟨v, h₁, h₂, h₃, h₄, ?_⟩
  have e : L.marking'.forget L.circleMarks_pos' ((r • f) v) =
      r • L.marking'.forget L.circleMarks_pos' (f v) := map_smul _ r (f v)
  refine ⟨e.symm ▸ Submodule.smul_mem _ r h, ?_⟩
  show r • φ i j (j + q) (Submodule.Quotient.mk w) = _
  rw [hw]
  exact congrArg Submodule.Quotient.mk (Subtype.ext e.symm)

/-- Homotopic chain maps induce the same map. -/
theorem Induces.congr {φ : GradedMap n D D'} (hφ : L.Induces n q f φ)
    (hf : L.IsChainMap n p q f) (hg : L.IsChainMap n p q g)
    (hfg : L.IsNullHomotopic n p q (f - g)) (hp : resolutionParity D + p = resolutionParity D') :
    L.Induces n q g φ := by
  refine ⟨hφ.1, fun i j w => ?_⟩
  obtain ⟨v, h₁, h₂, h₃, h₄, h, hw⟩ := hφ.2 i j w
  refine ⟨v, h₁, h₂, h₃, h₄, hg.forget_mem_complexCycles hp ⟨h₁, h₂, h₃, h₄⟩,
    hw.trans ((Submodule.Quotient.eq _).2 ?_)⟩
  show L.marking'.forget _ (f v) - L.marking'.forget _ (g v) ∈ complexBoundaries n D' i (j + q)
  rw [← map_sub]
  have hsub : L.IsChainMap n p q (f - g) := by
    rw [show f - g = f + (-1 : ℚ) • g by module]
    exact hf.add (hg.smul (-1))
  exact hfg.forget_mem_complexBoundaries hsub hp ⟨h₁, h₂, h₃, h₄⟩

/-- Composites induce composites. -/
theorem Induces.comp (e : L.marking' = L'.marking) {φ : GradedMap n D D'}
    {ψ : GradedMap n D' D''} {g : L'.marking.Chain →ₗ[ℚ] L'.marking'.Chain}
    (hψ : L'.Induces n q' g ψ) (hφ : L.Induces n q f φ)
    (hg : L'.IsChainMap n p' q' g) (hf : L.IsChainMap n p q f)
    (hp : resolutionParity D + p = resolutionParity D')
    (hp' : resolutionParity D' + p' = resolutionParity D'') :
    (L.trans L' e).Induces n (q + q') (g ∘ₗ LinkMarking.castChain e ∘ₗ f) (φ.comp ψ) := by
  obtain ⟨ν, ν', c₁, c₂, σ, τ, α, hs, hslot, harc⟩ := L'
  obtain rfl : L.marking' = ν := e
  refine ⟨congrArg₂ (· + ·) hφ.1 hψ.1, fun i j w => ?_⟩
  obtain ⟨v, hv⟩ := L.marking.exists_isCycleOver L.circleMarks_pos n w
  have hv' := hf.isCycleOver hp hv
  have key : ∀ (k k' : ℤ) (_ : k = j + φ.degree) (_ : k' = j + (q + q')),
      ∃ h : LinkMarking.forget ν' c₂ (g (f v)) ∈ complexCycles n D'' i k',
        (ψ i k k' ∘ₗ φ i j k) (Submodule.Quotient.mk w) =
          Submodule.Quotient.mk (⟨_, h⟩ : complexCycles n D'' i k') := by
    intro k k' hk hk'
    obtain rfl : k = j + q := hφ.1 ▸ hk
    obtain rfl : k' = j + q + q' := hk'.trans (add_assoc _ _ _).symm
    refine ⟨hg.forget_mem_complexCycles hp' hv', ?_⟩
    show ψ i (j + q) (j + q + q') (φ i j (j + q) (Submodule.Quotient.mk w)) = _
    refine (congrArg (ψ i (j + q) (j + q + q')) (hφ.apply_eq hf hp w hv)).trans ?_
    exact hψ.apply_eq hg hp' ⟨_, hf.forget_mem_complexCycles hp hv⟩ hv'
  obtain ⟨h, hk⟩ := key _ _ rfl rfl
  exact ⟨v, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, h, hk⟩

/-- The identity induces the identity. -/
theorem induces_id : L.source.Induces n 0 LinearMap.id (GradedMap.id n D) := by
  refine ⟨rfl, fun i j w => ?_⟩
  obtain ⟨v, hv⟩ := L.marking.exists_isCycleOver L.circleMarks_pos n w
  have key : ∀ j' : ℤ, j = j' → ∀ x : CubeChain D, x = (w : CubeChain D) →
      ∃ h : x ∈ complexCycles n D i j',
        GradedMap.id n D i j j' (Submodule.Quotient.mk w) =
          Submodule.Quotient.mk (⟨x, h⟩ : complexCycles n D i j') := by
    rintro _ rfl _ rfl
    exact ⟨w.2, LinearMap.congr_fun (dif_pos rfl) _⟩
  exact ⟨v, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, key _ (add_zero j).symm _ hv.2.1⟩

/-- The identity is a chain map of a diagram to itself, whatever is outside. -/
lemma source_isChainMap_id : L.source.IsChainMap n 0 0 LinearMap.id := by
  have hfix : ∀ {α β : Type} (σ : α ≃. β) a a', a' ∈ σ.trans σ.symm a → a = a' := by
    intro α β σ a a' h
    obtain ⟨b, hb, hb'⟩ := (PEquiv.mem_trans _ _ _ _).1 h
    exact PEquiv.inj σ hb ((PEquiv.mem_iff_mem _).1 hb')
  have one : ∀ {u : L.marking.Chain →ₗ[ℚ] L.marking.Chain},
      LinearMap.id ∘ₗ u = (-1 : ℚ) ^ (0 : ZMod 2).val • u ∘ₗ LinearMap.id := by
    intro u
    rw [ZMod.val_zero, pow_zero, one_smul]
    rfl
  refine ⟨⟨fun m m' h v => ?_, fun r r' h => ?_, fun c c' h => ?_⟩, fun p₀ i j v hv => ?_,
    Eq.symm ((congrArg (· • _) (pow_zero (-1 : ℚ))).trans (one_smul _ _)),
    0, ⟨fun m m' _ v => (smul_zero _).symm, fun r r' _ => ⟨?_, ?_⟩, fun c c' _ => ⟨?_, ?_⟩⟩,
    fun p₀ i j v _ s S a b h => absurd ?_ h, ?_⟩
  · obtain rfl := hfix _ _ _ h
    rfl
  · obtain rfl : r = r' := by
      rcases h with ⟨c, c', t, hc, rfl, rfl⟩ | ⟨k, k', hk, rfl, rfl⟩
      · rw [hfix _ _ _ hc]; rfl
      · rw [hfix _ _ _ hk]; rfl
    exact ⟨one, one⟩
  · obtain rfl := hfix _ _ _ h
    exact ⟨one, one⟩
  · rw [add_zero, add_zero, add_zero]
    exact hv
  · rw [LinearMap.zero_comp, LinearMap.comp_zero, smul_zero]
  · rw [LinearMap.zero_comp, LinearMap.comp_zero, smul_zero]
  · rw [LinearMap.zero_comp, LinearMap.comp_zero, smul_zero]
  · rw [LinearMap.zero_comp, LinearMap.comp_zero, smul_zero]
  · simp
  · rw [LinearMap.comp_zero, LinearMap.zero_comp, smul_zero, add_zero]
    exact LinearMap.ext fun v => sub_self _

/-- An equivalence induces bijections. -/
theorem IsHomotopyEquivalence.bijective (hf : L.IsHomotopyEquivalence n p f)
    (hp : resolutionParity D + p = resolutionParity D') {φ : GradedMap n D D'}
    (hφ : L.Induces n 0 f φ) (i j : ℤ) : Function.Bijective (φ i j j) := by
  obtain ⟨hf, g, hg, hgf, hfg⟩ := hf
  have hp' : resolutionParity D' + p = resolutionParity D := by
    rw [← hp, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  obtain ⟨ψ, hψ⟩ := hg.exists_induces hp'
  have hgf' : L.source.Induces n 0 LinearMap.id (φ.comp ψ) := by
    have hc := hg.comp (L := L) rfl hf
    rw [CharTwo.add_self_eq_zero, add_zero] at hc
    have hi := hψ.comp (L := L) rfl hφ hg hf hp hp'
    rw [add_zero] at hi
    exact hi.congr hc (source_isChainMap_id (L := L)) hgf (add_zero _)
  have hfg' : L.symm.source.Induces n 0 LinearMap.id (ψ.comp φ) := by
    have hc := hf.comp (L := L.symm) rfl hg
    rw [CharTwo.add_self_eq_zero, add_zero] at hc
    have hi := hφ.comp (L := L.symm) rfl hψ hf hg hp' hp
    rw [add_zero] at hi
    exact hi.congr hc (source_isChainMap_id (L := L.symm)) hfg (add_zero _)
  have h₁ := hgf'.eq (induces_id (L := L)) (source_isChainMap_id (L := L)) (add_zero _)
  have h₂ := hfg'.eq (induces_id (L := L.symm)) (source_isChainMap_id (L := L.symm)) (add_zero _)
  have key : ∀ {E E' : LinkDiagram} (α : GradedMap n E E') (β : GradedMap n E' E),
      α.degree = 0 → α.comp β = GradedMap.id n E → ∀ x, β i j j (α i j j x) = x := by
    intro E E' α β hα h x
    have hcomp : ∀ k, k = j → β i k j (α i j k x) = (α.comp β) i j j x → β i j j (α i j j x) = x :=
      fun k hk hx => by
        subst hk
        rw [hx, h]
        exact LinearMap.congr_fun (dif_pos rfl) x
    exact hcomp (j + α.degree) (by rw [hα, add_zero]) rfl
  exact Function.bijective_iff_has_inverse.2
    ⟨ψ i j j, key φ ψ hφ.1 h₁, key ψ φ hψ.1 h₂⟩

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky

end
