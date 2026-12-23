/-
A frame maps a planar algebra to the graph model of its graph.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.GraphModel
import Canon.Lemmas.PlanarAlgebra.Embedding.Map

/-!
# The homomorphism to the graph model

An edge frame is in particular a weighted bipartite graph, the side of a vertex being the parity
of its depth and the eigenvalue being the loop value.  The coefficients of boxes at loops form a
family of linear maps to the functions on the loops of this graph that commutes with cups, caps,
insertions and reflection, and is injective as soon as one vertex is the root.

## Main definitions

* `PlanarEmbedding.EdgeFrame.dartGraph`: the weighted graph of a frame.
* `PlanarEmbedding.EdgeFrame.toModel`: the maps to functions on its loops.

## Main results

* `toModel_unit`, `toModel_cup`, `toModel_cap`, `toModel_ins`, `toModel_adj`: compatibility.
* `PlanarEmbedding.EdgeFrame.toModel_eq_zero`: injectivity.
-/

noncomputable section

namespace PlanarEmbedding

open DartWalk ComplexConjugate

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]
  {K : SubfactorCalculus W} {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

namespace EdgeFrame

variable (F : EdgeFrame K V E)

/-- The weighted bipartite graph of a frame. -/
def dartGraph : DartGraph V E where
  src := F.src
  tgt := F.tgt
  rev := F.rev
  col v := shade false (F.dep v)
  lam := F.lam
  δ := K.δ
  rev_rev := F.rev_rev
  src_rev := F.src_rev
  col_tgt e := by
    have h : Even (F.dep (F.src e) + 1 + F.dep (F.tgt e)) := F.dep_parity e
    exact (shade_eq_of_even false h).symm.trans (shade_succ false _)
  lam_pos := F.lam_pos
  eigen := F.eigen

open Classical in
/-- The function on loops of a box with `m` points. -/
def toModel (s : Bool) (m : ℕ) : W s →ₗ[ℂ] F.dartGraph.Space s where
  toFun y v l := if F.dartGraph.IsLoop s m v l then F.phi s v l y else 0
  map_add' x y := funext fun v => funext fun l => by
    simp only [map_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c y := funext fun v => funext fun l => by
    simp only [map_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp

variable {F} {s t : Bool} {m : ℕ}

/-- On a loop the function is the coefficient. -/
theorem toModel_apply {v : V} {l : List E} (h : F.dartGraph.IsLoop s m v l) (y : W s) :
    F.toModel s m y v l = F.phi s v l y :=
  if_pos h

/-- Away from the loops the function vanishes. -/
theorem toModel_apply_of_not {v : V} {l : List E} (h : ¬F.dartGraph.IsLoop s m v l) (y : W s) :
    F.toModel s m y v l = 0 :=
  if_neg h

variable (F)

/-- The function of a box lives on the loops of its number of points. -/
theorem toModel_mem (y : W s) : F.toModel s m y ∈ F.dartGraph.graded s m :=
  fun _ _ h => by_contra fun hl => h (toModel_apply_of_not hl y)

/-- The empty diagram goes to the empty diagram. -/
theorem toModel_unit (s : Bool) : F.toModel s 0 (K.unit s) = F.dartGraph.starCalculus.unit s := by
  refine DartGraph.ext_loops (F.toModel_mem _) (F.dartGraph.unit_mem s) fun v l hl => ?_
  obtain rfl : l = [] := List.length_eq_zero_iff.mp hl.length_eq
  rw [toModel_apply hl, F.phi_unit hl.col_eq.symm]
  exact (if_pos ⟨hl.col_eq, rfl⟩).symm

/-- The maps commute with local minima. -/
theorem toModel_cup (hm : Even m) {p : ℕ} (hp : p ≤ m) {y : W s} (hy : y ∈ K.gr s m) :
    F.toModel s (m + 2) (K.cup p y) =
      F.dartGraph.starCalculus.cup p (F.toModel s m y) := by
  refine DartGraph.ext_loops (F.toModel_mem _) (DartGraph.cup_mem (F.toModel_mem _) hp)
    fun v l hl => ?_
  obtain ⟨a, b, rfl, ha, hb⟩ := DartGraph.exists_split (p := p) (q := m + 2 - p)
    (by rw [hl.length_eq]; omega)
  obtain ⟨e, f, b, rfl⟩ : ∃ e f b', b = e :: f :: b' := by
    rcases b with _ | ⟨e, _ | ⟨f, b⟩⟩
    · simp at hb; omega
    · simp at hb; omega
    · exact ⟨e, f, b, rfl⟩
  simp only [List.length_cons] at hb
  have hw : IsWalk F.src F.tgt v (a ++ e :: f :: b) := hl.isWalk
  have hend : endV F.tgt v (a ++ e :: f :: b) = v := hl.endV_eq
  have hsrc : F.src e = endV F.tgt v a := ((isWalk_cons _ _ _).mp ((isWalk_append _ _ _).mp hw).2).1
  subst ha
  rw [toModel_apply hl, F.phi_cup hm hl.col_eq.symm hy (by omega) hw hend]
  refine Eq.trans ?_ (DartGraph.cup_append (F.toModel s m y) v e f b rfl).symm
  by_cases hf : f = F.rev e
  · have hab : F.dartGraph.IsLoop s m v (a ++ b) := by
      subst hf
      refine ⟨hl.col_eq, by simp; omega, ?_, ?_⟩
      · show IsWalk F.src F.tgt v (a ++ b)
        simp only [isWalk_append, isWalk_cons, F.tgt_rev, hsrc] at hw ⊢
        exact ⟨hw.1, hw.2.2.2⟩
      · show endV F.tgt v (a ++ b) = v
        simpa [F.tgt_rev, hsrc] using hend
    rw [if_pos hf, if_pos (show f = F.dartGraph.rev e ∧ F.dartGraph.src e = endV F.dartGraph.tgt v a from ⟨hf, hsrc⟩), toModel_apply hab]
    rfl
  · rw [if_neg hf, if_neg fun h => hf h.1]

/-- The maps commute with local maxima. -/
theorem toModel_cap (hm : Even m) {p : ℕ} (hp : p ≤ m) {y : W s} (hy : y ∈ K.gr s (m + 2)) :
    F.toModel s m (K.cap p y) = F.dartGraph.starCalculus.cap p (F.toModel s (m + 2) y) := by
  refine DartGraph.ext_loops (F.toModel_mem _) (DartGraph.cap_mem (F.toModel_mem _))
    fun v l hl => ?_
  obtain ⟨a, b, rfl, ha, hb⟩ := DartGraph.exists_split (p := p) (q := m - p)
    (by rw [hl.length_eq]; omega)
  have hw : IsWalk F.src F.tgt v (a ++ b) := hl.isWalk
  have hend : endV F.tgt v (a ++ b) = v := hl.endV_eq
  subst ha
  rw [toModel_apply hl, F.phi_cap hm hl.col_eq.symm hy (by omega) hw hend]
  refine Eq.trans ?_ (DartGraph.cap_append (F.toModel s (m + 2) y) v b rfl).symm
  refine Finset.sum_congr rfl fun e he => ?_
  have hsrc : F.src e = endV F.tgt v a := (Finset.mem_filter.mp he).2
  have hloop : F.dartGraph.IsLoop s (m + 2) v (a ++ e :: F.rev e :: b) := by
    refine ⟨hl.col_eq, by simp; omega, ?_, ?_⟩
    · show IsWalk F.src F.tgt v _
      simp only [isWalk_append, isWalk_cons] at hw ⊢
      exact ⟨hw.1, hsrc, F.src_rev e, by rw [F.tgt_rev, hsrc]; exact hw.2⟩
    · show endV F.tgt v _ = v
      simpa [F.tgt_rev, hsrc] using hend
  rw [show F.dartGraph.rev e = F.rev e from rfl, toModel_apply hloop]
  rfl

/-- The maps commute with insertions. -/
theorem toModel_ins (hm : Even m) {p j : ℕ} (hj : Even j) (hp : p ≤ m) (ht : t = shade s p)
    {x : W t} {y : W s} (hx : x ∈ K.gr t j) (hy : y ∈ K.gr s m) :
    F.toModel s (m + j) (K.ins p x y) =
      F.dartGraph.starCalculus.ins p (F.toModel t j x) (F.toModel s m y) := by
  refine DartGraph.ext_loops (F.toModel_mem _)
    (DartGraph.ins_mem (F.toModel_mem _) (F.toModel_mem _)) fun v l hl => ?_
  obtain ⟨a, c, b, rfl, ha, hc, hb⟩ := DartGraph.exists_split₃ (p := p) (q := j) (r := m - p)
    (by rw [hl.length_eq]; omega)
  have hw : IsWalk F.src F.tgt v (a ++ (c ++ b)) := hl.isWalk
  have hend : endV F.tgt v (a ++ (c ++ b)) = v := hl.endV_eq
  subst ha hc
  rw [toModel_apply hl, F.phi_ins hm hj hl.col_eq.symm ht hx hy (by omega) hw hend]
  refine Eq.trans ?_ (DartGraph.ins_append (F.toModel_mem x) (F.toModel s m y) v b rfl rfl).symm
  obtain ⟨hwa, hwcb⟩ := (isWalk_append _ _ _).mp hw
  obtain ⟨hwc, hwb⟩ := (isWalk_append _ _ _).mp hwcb
  by_cases hce : endV F.tgt (endV F.tgt v a) c = endV F.tgt v a
  · have hlc : F.dartGraph.IsLoop t c.length (endV F.tgt v a) c :=
      ⟨(F.shade_endV hwa hl.col_eq.symm).symm.trans ht.symm, rfl, hwc, hce⟩
    have hlab : F.dartGraph.IsLoop s m v (a ++ b) := by
      refine ⟨hl.col_eq, by simp; omega, ?_, ?_⟩
      · exact (isWalk_append _ _ _).mpr ⟨hwa, hce ▸ hwb⟩
      · show endV F.tgt v (a ++ b) = v
        rw [endV_append, endV_append, hce] at hend
        rwa [endV_append]
    rw [if_pos hce, toModel_apply hlab]
    exact congrArg (· * _) (toModel_apply hlc x).symm
  · rw [if_neg hce]
    exact (mul_eq_zero_of_left (toModel_apply_of_not (fun h => hce h.endV_eq) x) _).symm

/-- The maps commute with reflection. -/
theorem toModel_adj (hm : Even m) {y : W s} (hy : y ∈ K.gr s m) :
    F.toModel s m (K.adj y) = F.dartGraph.starCalculus.adj (F.toModel s m y) := by
  refine DartGraph.ext_loops (F.toModel_mem _) (DartGraph.adj_mem (F.toModel_mem _))
    fun v l hl => ?_
  rw [toModel_apply hl, F.phi_adj hm hl.col_eq.symm hy
    (mem_walksTo.mpr ⟨hl.length_eq, hl.isWalk, hl.endV_eq⟩)]
  exact congrArg conj (toModel_apply hl.revWalk y).symm

/-- With a root, a box whose function is zero is zero. -/
theorem toModel_eq_zero {r : V} (hd : F.dep r = 0) (hp : F.proj r = K.unit false) (hm : Even m)
    {y : W s} (hy : y ∈ K.gr s m) (h : F.toModel s m y = 0) : y = 0 := by
  have key : ∀ v, shade false (F.dep v) = s → ∀ l ∈ walksTo F.src F.tgt v v m,
      F.phi s v l y = 0 := by
    intro v hv l hl
    obtain ⟨h1, h2, h3⟩ := mem_walksTo.mp hl
    rw [← toModel_apply (⟨hv, h1, h2, h3⟩ : F.dartGraph.IsLoop s m v l) y, h]
    rfl
  cases s with
  | false => exact F.eq_zero_of_phi_root hd hp hm hy fun l hl => key r (by rw [hd]; rfl) l hl
  | true =>
    refine F.eq_zero_of_phi_odd hd hp hm hy fun e he l hl => key _ ?_ l hl
    have h1 : Even (0 + 1 + F.dep (F.tgt e)) := by
      have := F.dep_parity e
      rwa [he, hd] at this
    exact (shade_eq_of_even false h1).symm

end EdgeFrame

end PlanarEmbedding

end
