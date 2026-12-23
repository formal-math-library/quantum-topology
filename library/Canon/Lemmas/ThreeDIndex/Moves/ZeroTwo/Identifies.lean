/-
The identification of peripheral homology by a 0–2 move.
-/
import Canon.Lemmas.ThreeDIndex.EssentialRep
import Canon.Lemmas.ThreeDIndex.Moves.ZeroTwo.PullVertex

/-!
# The identification of peripheral homology by a 0–2 move

Every cycle before the move extends through the pillow, and every cycle after it is homologous to
one whose restriction to the old triangles is a cycle.  A cycle that restricts to zero is a
boundary, and a cycle that is the restriction of a boundary is one.  So the move identifies the
peripheral homology groups.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- A cycle has opposite values on glued sides. -/
theorem flux_neighbourSide {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (hφ : φ ∈ T.peripheralCycles)
    (t : T.Tet) {a b : Fin 4} (hab : a ≠ b) :
    φ (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.neighbourSide t b).2 = -φ t a b := by
  obtain ⟨f, i, hf⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = b := by simp [hf]
  cases i
  · rw [neighbourSide_side_false, gluingPerm_side_false]
    exact hφ.2.2.1 f a hab
  · rw [neighbourSide_side_true, gluingPerm_side_true]
    have h := hφ.2.2.1 f ((T.perm f).symm a) (fun e => hab (by
      rw [← T.perm_apex f, ← e, apply_symm_apply]))
    rw [apply_symm_apply] at h
    rw [h, neg_neg]

/-- When all vertices are ideal, a function with opposite values on glued sides and zero sums is a
cycle. -/
theorem mem_peripheralCycles_of_glue (hi : ∀ t a, T.ideal t a) {φ : T.Tet → Fin 4 → Fin 4 → ℤ}
    (h₁ : ∀ t a, φ t a a = 0) (h₂ : ∀ t a, ∑ b, φ t a b = 0)
    (h₃ : ∀ t b a, a ≠ b →
      φ (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.neighbourSide t b).2 = -φ t a b) :
    φ ∈ T.peripheralCycles := by
  refine ⟨h₁, h₂, fun f a ha => ?_, fun t a _ hn => absurd (hi t a) hn⟩
  have h := h₃ (T.side (f, false)).1 (T.side (f, false)).2 a ha
  rwa [neighbourSide_side_false, gluingPerm_side_false] at h

namespace ZeroTwoMove

variable {M' : Type*} [TopologicalSpace M'] {T' : GluedTetrahedra M'} (m : ZeroTwoMove T T')

/-- The corner of a cut side at the named vertices, after the move. -/
def cutCorner (p i : Fin 2) (v w : Fin 4) (h : v ≠ w) : T'.CuspVertex :=
  T'.vertexAt ⟨((m.keep (m.cutSide p i).1).1, m.cutMap p i v, m.cutMap p i w),
    (m.cutMap p i).injective.ne h⟩

/-- The third named vertex of a face. -/
def thirdVertex (i : Fin 2) : Fin 4 :=
  ![2, 3] i

/-- A named ordering at an end of the common edge. -/
theorem exists_named_order : ∀ (i : Fin 2) (v w : Fin 4), v = 0 ∧ w = 1 ∨ v = 1 ∧ w = 0 →
    ∃ ν : Perm (Fin 4), ν 0 = v ∧ ν 1 = cavityApex i ∧ ν 2 = w ∧ ν 3 = thirdVertex i := by
  decide +kernel

/-- On the two sides of a face the fluxes of weights after the move differ by the weights at the
two copies of an end of the common edge. -/
theorem sum_flux_cutSide (hT : T.IsOrientedIdeal) (i : Fin 2) {v w : Fin 4}
    (hvw : v = 0 ∧ w = 1 ∨ v = 1 ∧ w = 0) :
    ∃ ε : ℤ, ε * ε = 1 ∧ ∀ u : T'.CuspVertex → ℤ,
      ∑ p, T'.sideFlux (T'.vertexWeight u) (m.keep (m.cutSide p i).1).1 (m.cutMap p i v)
          (m.cutSide p i).2 =
        ε * (u (m.cutCorner 0 i v w (by rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)) -
          u (m.cutCorner 1 i v w (by rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide))) := by
  obtain ⟨ν, h0, h1, h2, h3⟩ := exists_named_order i v w hvw
  have hvw' : v ≠ w := h0 ▸ h2 ▸ ν.injective.ne (by decide)
  have hvt : v ≠ thirdVertex i := h0 ▸ h3 ▸ ν.injective.ne (by decide)
  refine ⟨(Perm.sign (m.cutMap 0 i * ν) : ℤ), ?_, fun u => ?_⟩
  · rcases Int.units_eq_one_or (Perm.sign (m.cutMap 0 i * ν)) with e | e <;> simp [e]
  have hflux : ∀ p, T'.sideFlux (T'.vertexWeight u) (m.keep (m.cutSide p i).1).1 (m.cutMap p i v)
      (m.cutSide p i).2 = (Perm.sign (m.cutMap p i * ν) : ℤ) *
        (u (m.cutCorner p i v w hvw') - u (m.cutCorner p i v (thirdVertex i) hvt)) := by
    intro p
    have h := sideFlux_eq_sign (T'.vertexWeight u) (m.keep (m.cutSide p i).1).1 (m.cutMap p i * ν)
    simp only [Perm.mul_apply, h0, h1, h2, h3, cutMap_apex,
      T'.vertexWeight_of_ne u _ ((m.cutMap p i).injective.ne hvw'),
      T'.vertexWeight_of_ne u _ ((m.cutMap p i).injective.ne hvt)] at h
    exact h
  have hthird : m.cutCorner 0 i v (thirdVertex i) hvt = m.cutCorner 1 i v (thirdVertex i) hvt := by
    refine (m.vertexAt_keep_gluingPerm (m.cutSide 0 i).1 (m.cutSide 0 i).2 _ _ ?_ ?_
      ((m.cutMap 0 i).injective.ne hvt) ?_).trans (congrArg T'.vertexAt (Subtype.ext ?_))
    · rw [← m.cutMap_apex]
      exact (m.cutMap 0 i).injective.ne (h0 ▸ h1 ▸ ν.injective.ne (by decide))
    · rw [← m.cutMap_apex]
      exact (m.cutMap 0 i).injective.ne (h3 ▸ h1 ▸ ν.injective.ne (by decide))
    · rintro ⟨p, j, hside, hpair⟩
      obtain ⟨rfl, rfl⟩ := m.cutSide_injective (p := 0) (i := i) (p' := p) (i' := j) hside
      have h01 : ({v, thirdVertex i} : Finset (Fin 4)) = {0, 1} :=
        Finset.image_injective (m.cutMap 0 i).injective (by
          simpa [image_insert, image_singleton] using hpair)
      have key : ∀ i : Fin 2, ({0, thirdVertex i} : Finset (Fin 4)) ≠ {0, 1} ∧
          ({1, thirdVertex i} : Finset (Fin 4)) ≠ {0, 1} := by decide
      rcases hvw with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact (key i).1 h01
      · exact (key i).2 h01
    · have hn : T.neighbourSide (m.cutSide 0 i).1 (m.cutSide 0 i).2 = m.cutSide 1 i :=
        m.neighbourSide_cutSide 0 i
      have hg := m.gluingPerm_cutSide 0 i
      simp only [hn, ← Perm.mul_apply, hg]
      rfl
  have hsgn : Perm.sign (m.cutMap 1 i * ν) = -Perm.sign (m.cutMap 0 i * ν) := by
    rw [show m.cutMap 1 i = T.gluingPerm (m.cutSide 0 i).1 (m.cutSide 0 i).2 * m.cutMap 0 i from
      (m.gluingPerm_cutSide 0 i).symm, mul_assoc, Perm.sign_mul, hT.sign_gluingPerm]
    simp
  rw [Fin.sum_univ_two, hflux, hflux, hsgn, hthird]
  push_cast
  ring

/-- A cycle that agrees on the old triangles with a boundary is a boundary. -/
theorem mem_peripheralBoundaries_of_agree (hT : T.IsOrientedIdeal)
    {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (hφ : φ ∈ T.peripheralCycles)
    {φ' : T'.Tet → Fin 4 → Fin 4 → ℤ} (hφ' : φ' ∈ T'.peripheralBoundaries)
    (h : ∀ t a b, φ' (m.keep t).1 a b = φ t a b) : φ ∈ T.peripheralBoundaries := by
  obtain ⟨u, rfl⟩ := hφ'
  have hends : ∀ (p i : Fin 2) (v w : Fin 4), ∀ hne : v ≠ w, (v = 0 ∧ w = 1 ∨ v = 1 ∧ w = 0) →
      u (m.cutCorner p i v w hne) = u (m.cutCorner (p + 1) i v w hne) := by
    intro p i v w hne hvw
    obtain ⟨ε, hε, he'⟩ := m.sum_flux_cutSide hT i hvw
    have he := he' u
    have hva : v ≠ cavityApex i := by
      have key : ∀ i : Fin 2, 0 ≠ cavityApex i ∧ 1 ≠ cavityApex i := by decide
      rcases hvw with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact (key i).1
      · exact (key i).2
    have h0 := flux_neighbourSide hφ (m.cutSide 0 i).1
      (a := m.cutMap 0 i v) (b := (m.cutSide 0 i).2)
      (by rw [← m.cutMap_apex]; exact (m.cutMap 0 i).injective.ne hva)
    rw [m.neighbourSide_cutSide, ← Perm.mul_apply, m.gluingPerm_cutSide] at h0
    rw [show ((0 : Fin 2) + 1) = 1 from rfl] at h0
    rw [Fin.sum_univ_two] at he
    change ∀ t a b, T'.sideFlux (T'.vertexWeight u) (m.keep t).1 a b = φ t a b at h
    rw [h, h] at he
    rw [h0, add_neg_cancel] at he
    have : u (m.cutCorner 0 i v w hne) = u (m.cutCorner 1 i v w hne) := by
      rcases mul_eq_zero.1 he.symm with e | e
      · rw [e] at hε; simp at hε
      · exact sub_eq_zero.1 e
    fin_cases p
    · exact this
    · exact this.symm
  obtain ⟨g, hg⟩ := exists_lift_cuspVertex (T := T)
    (fun x => u (T'.vertexAt ⟨((m.keep x.1.1).1, x.1.2.1, x.1.2.2), x.2⟩))
    (fun t b a c hac hab hcb => by
      by_cases hc : m.IsCutCorner t b a c
      · obtain ⟨p, i, hside, hpair⟩ := hc
        obtain rfl : t = (m.cutSide p i).1 := congrArg Prod.fst hside
        obtain rfl : b = (m.cutSide p i).2 := congrArg Prod.snd hside
        obtain ⟨v, rfl⟩ := (m.cutMap p i).surjective a
        obtain ⟨w, rfl⟩ := (m.cutMap p i).surjective c
        have hvw : v ≠ w := fun e => hac (congrArg _ e)
        have h01 : ({v, w} : Finset (Fin 4)) = {0, 1} :=
          Finset.image_injective (m.cutMap p i).injective (by
            simpa [image_insert, image_singleton] using hpair)
        have h01' : ∀ v w : Fin 4, v ≠ w → ({v, w} : Finset (Fin 4)) = {0, 1} →
            v = 0 ∧ w = 1 ∨ v = 1 ∧ w = 0 := by decide
        refine (hends p i v w hvw (h01' v w hvw h01)).trans (congrArg u ?_)
        refine congrArg T'.vertexAt (Subtype.ext ?_)
        simp only [m.neighbourSide_cutSide, ← Perm.mul_apply, m.gluingPerm_cutSide]
      · exact congrArg u (m.vertexAt_keep_gluingPerm t b a c hab hcb hac hc))
  refine ⟨g, funext fun t => funext fun a => funext fun b => ?_⟩
  rw [← h t a b]
  have hw : ∀ c, T.vertexWeight g t a c = T'.vertexWeight u (m.keep t).1 a c := fun c => by
    unfold vertexWeight
    split_ifs with hac
    · exact hg _
    · rfl
  simp only [sideFlux, hw]

/-- A boundary before the move extends to one after it. -/
theorem exists_boundary_extension
    {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (hφ : φ ∈ T.peripheralBoundaries) :
    ∃ φ' ∈ T'.peripheralBoundaries, ∀ t a b, φ' (m.keep t).1 a b = φ t a b := by
  obtain ⟨u, rfl⟩ := hφ
  obtain ⟨q, hq, -⟩ := m.exists_pullVertex
  refine ⟨_, ⟨fun v => (q v).elim 0 u, rfl⟩, fun t a b => ?_⟩
  have hw : ∀ c, T'.vertexWeight (fun v => (q v).elim 0 u) (m.keep t).1 a c =
      T.vertexWeight u t a c := fun c => by
    unfold vertexWeight
    split_ifs with hac
    · show (q _).elim 0 u = _
      rw [hq t a c hac]; rfl
    · rfl
  simp only [sideFlux, hw]

/-- The flux into the cavity from the first side of a face at a named vertex. -/
def cutFlux (φ : T.Tet → Fin 4 → Fin 4 → ℤ) (i : Fin 2) (v : Fin 4) : ℤ :=
  φ (m.outerSide i).1 (m.outerMap i v) (m.outerSide i).2

/-- The flux of the extension in the first new tetrahedron, by named vertices. -/
def pillowFlux (φ : T.Tet → Fin 4 → Fin 4 → ℤ) (v o : Fin 4) : ℤ :=
  if v = o then 0
  else ![if v = 1 then m.cutFlux φ 0 1 + m.cutFlux φ 1 1 else 0,
    m.cutFlux φ 0 v + m.cutFlux φ 1 v, -m.cutFlux φ 1 v, -m.cutFlux φ 0 v] o

open Classical in
/-- The extension of a flux through the pillow. -/
def extendFlux (φ : T.Tet → Fin 4 → Fin 4 → ℤ) (t' : T'.Tet) (a b : Fin 4) : ℤ :=
  if h : ∃ p, m.pillow p = t' then
    (if h.choose = 0 then 1 else -1) *
      m.pillowFlux φ ((m.label h.choose).symm a) ((m.label h.choose).symm b)
  else φ (m.keep.symm ⟨t', fun ⟨p, hp⟩ => h ⟨p, hp⟩⟩) a b

/-- The extension on an old tetrahedron. -/
theorem extendFlux_keep (φ : T.Tet → Fin 4 → Fin 4 → ℤ) (t : T.Tet) (a b : Fin 4) :
    m.extendFlux φ (m.keep t).1 a b = φ t a b := by
  unfold extendFlux
  rw [dif_neg]
  · congr 1
    exact m.keep.symm_apply_apply t
  · rintro ⟨p, hp⟩
    exact (m.keep t).2 ⟨p, hp⟩

/-- The extension on a new tetrahedron. -/
theorem extendFlux_pillow (φ : T.Tet → Fin 4 → Fin 4 → ℤ) (p : Fin 2) (v o : Fin 4) :
    m.extendFlux φ (m.pillow p) (m.label p v) (m.label p o) =
      (if p = 0 then 1 else -1) * m.pillowFlux φ v o := by
  have hex : ∃ q, m.pillow q = m.pillow p := ⟨p, rfl⟩
  unfold extendFlux
  rw [dif_pos hex, m.pillow_injective hex.choose_spec, symm_apply_apply, symm_apply_apply]

/-- The flux on the two sides of a cut face. -/
theorem flux_cutSide {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (hφ : φ ∈ T.peripheralCycles) (p i : Fin 2)
    (v : Fin 4) : φ (m.cutSide p i).1 (m.cutMap p i v) (m.cutSide p i).2 =
      (if p = 0 then 1 else -1) * m.cutFlux φ i v := by
  fin_cases p
  · simp [cutSide, cutMap, cutFlux]
  · by_cases hv : v = cavityApex i
    · subst hv
      show φ (m.cutSide 1 i).1 (m.cutMap 1 i (cavityApex i)) (m.cutSide 1 i).2 = _
      rw [m.cutMap_apex, hφ.1, cutFlux, m.outerMap_apex, hφ.1]
      simp
    · have hne : m.outerMap i v ≠ (m.outerSide i).2 := by
        rw [← m.outerMap_apex]; exact (m.outerMap i).injective.ne hv
      simpa [cutSide, cutMap, cutFlux] using flux_neighbourSide hφ (m.outerSide i).1 hne

/-- **Every cycle extends through the pillow.** -/
theorem extendFlux_mem (hi : ∀ t a, T'.ideal t a) {φ : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hφ : φ ∈ T.peripheralCycles) :
    m.extendFlux φ ∈ T'.peripheralCycles := by
  have hapex : ∀ i, m.cutFlux φ i (cavityApex i) = 0 := fun i => by
    rw [cutFlux, m.outerMap_apex, hφ.1]
  have ha0 : m.cutFlux φ 0 3 = 0 := hapex 0
  have ha1 : m.cutFlux φ 1 2 = 0 := hapex 1
  refine mem_peripheralCycles_of_glue hi (fun t' a => ?_) (fun t' a => ?_) fun t' b a hab => ?_
  · rcases m.tet_cases t' with ⟨p, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨v, rfl⟩ := (m.label p).surjective a
      rw [m.extendFlux_pillow, pillowFlux, if_pos rfl, mul_zero]
    · rw [m.extendFlux_keep, hφ.1]
  · rcases m.tet_cases t' with ⟨p, rfl⟩ | ⟨t, rfl⟩
    · obtain ⟨v, rfl⟩ := (m.label p).surjective a
      rw [← Equiv.sum_comp (m.label p)]
      simp only [m.extendFlux_pillow, ← mul_sum]
      refine mul_eq_zero_of_right _ ?_
      fin_cases v <;> simp [pillowFlux, Fin.sum_univ_four, ha0, ha1]
    · simp only [m.extendFlux_keep, hφ.2.1]
  rcases m.tet_cases t' with ⟨p, rfl⟩ | ⟨t, rfl⟩
  · obtain ⟨o, rfl⟩ := (m.label p).surjective b
    obtain ⟨v, rfl⟩ := (m.label p).surjective a
    rcases apex_cases o with ho | ⟨i, rfl⟩
    · obtain ⟨h1, h2⟩ := m.glue_pillow_inner p o ho
      simp only [h1, h2, Perm.mul_apply, Perm.inv_def, symm_apply_apply, m.extendFlux_pillow]
      fin_cases p <;> simp
    · obtain ⟨h1, h2⟩ := m.glue_pillow_outer p i
      simp only [h1, h2, Perm.mul_apply, Perm.inv_def, symm_apply_apply, m.extendFlux_pillow,
        m.extendFlux_keep, m.flux_cutSide hφ]
      have hv : v ≠ cavityApex i := fun e => hab (congrArg _ e)
      fin_cases i <;> fin_cases p <;> simp [pillowFlux, cavityApex] at hv ⊢ <;> simp [hv]
  · rcases m.cut_or_glue_keep t b with ⟨p, i, hpi⟩ | ⟨hn, hg⟩
    · obtain rfl : t = (m.cutSide p i).1 := congrArg Prod.fst hpi
      obtain rfl : b = (m.cutSide p i).2 := congrArg Prod.snd hpi
      obtain ⟨v, rfl⟩ := (m.cutMap p i).surjective a
      obtain ⟨h1, h2⟩ := m.glue_cutSide p i
      simp only [h1, h2, Perm.mul_apply, Perm.inv_def, symm_apply_apply, m.extendFlux_pillow,
        m.extendFlux_keep, m.flux_cutSide hφ]
      have hv : v ≠ cavityApex i := fun e => hab (by rw [e, cutMap_apex])
      fin_cases i <;> fin_cases p <;> simp [pillowFlux, cavityApex] at hv ⊢ <;> simp [hv]
    · simp only [hn, hg, m.extendFlux_keep, flux_neighbourSide hφ t hab]

/-- A cycle that vanishes on the old triangles and at two inner sides vanishes. -/
theorem eq_zero_of_pillow {δ : T'.Tet → Fin 4 → Fin 4 → ℤ} (hδ : δ ∈ T'.peripheralCycles)
    (hold : ∀ t a b, δ (m.keep t).1 a b = 0)
    (h2 : δ (m.pillow 0) (m.label 0 2) (m.label 0 0) = 0)
    (h3 : δ (m.pillow 0) (m.label 0 3) (m.label 0 0) = 0) : δ = 0 := by
  let d (p : Fin 2) (v o : Fin 4) : ℤ := δ (m.pillow p) (m.label p v) (m.label p o)
  have hdiag : ∀ p v, d p v v = 0 := fun p v => hδ.1 _ _
  have houter : ∀ p i v, d p v (cavityApex i) = 0 := fun p i v => by
    by_cases hv : v = cavityApex i
    · rw [hv]; exact hdiag p _
    · have h := flux_neighbourSide hδ (m.pillow p) ((m.label p).injective.ne hv)
      obtain ⟨e1, e2⟩ := m.glue_pillow_outer p i
      simp only [e1, e2, Perm.mul_apply, Perm.inv_def, symm_apply_apply, hold] at h
      show δ _ _ _ = 0
      omega
  have hinner : ∀ o, (o = 0 ∨ o = 1) → ∀ v, d 1 v o = -d 0 v o := fun o ho v => by
    by_cases hv : v = o
    · rw [hv, hdiag, hdiag, neg_zero]
    · have h := flux_neighbourSide hδ (m.pillow 0) ((m.label 0).injective.ne hv)
      obtain ⟨e1, e2⟩ := m.glue_pillow_inner 0 o ho
      simp only [e1, e2, Perm.mul_apply, Perm.inv_def, symm_apply_apply] at h
      exact h
  have hsum : ∀ v, d 0 v 0 + d 0 v 1 = 0 := fun v => by
    have h := hδ.2.1 (m.pillow 0) (m.label 0 v)
    rw [← Equiv.sum_comp (m.label 0), Fin.sum_univ_four] at h
    have a2 : d 0 v 2 = 0 := houter 0 1 v
    have a3 : d 0 v 3 = 0 := houter 0 0 v
    show δ _ _ _ + δ _ _ _ = 0
    simp only [d] at a2 a3
    omega
  have h00 : ∀ v, d 0 v 0 = 0 := fun v => by
    fin_cases v
    · exact hdiag 0 0
    · have := hsum 1; rw [hdiag 0 1] at this; simpa using this
    · exact h2
    · exact h3
  have hd : ∀ p v o, d p v o = 0 := by
    intro p v o
    rcases apex_cases o with ho | ⟨i, rfl⟩
    · have h0 : d 0 v o = 0 := by
        rcases ho with rfl | rfl
        · exact h00 v
        · have := hsum v; rw [h00 v, zero_add] at this; exact this
      fin_cases p
      · exact h0
      · show d 1 v o = 0
        rw [hinner o ho v, h0, neg_zero]
    · exact houter p i v
  funext t' a b
  rcases m.tet_cases t' with ⟨p, rfl⟩ | ⟨t, rfl⟩
  · obtain ⟨v, rfl⟩ := (m.label p).surjective a
    obtain ⟨o, rfl⟩ := (m.label p).surjective b
    exact hd p v o
  · exact hold t a b

/-- **A cycle that vanishes on the old triangles is a boundary.** -/
theorem mem_peripheralBoundaries_of_vanish (hT' : T'.IsOrientedIdeal)
    {δ : T'.Tet → Fin 4 → Fin 4 → ℤ} (hδ : δ ∈ T'.peripheralCycles)
    (hold : ∀ t a b, δ (m.keep t).1 a b = 0) : δ ∈ T'.peripheralBoundaries := by
  classical
  obtain ⟨q, hq, hqp⟩ := m.exists_pullVertex
  let P (v w : Fin 4) (h : v ≠ w) : T'.CuspVertex :=
    T'.vertexAt ⟨(m.pillow 0, m.label 0 v, m.label 0 w), (m.label 0).injective.ne h⟩
  have hqP : ∀ v w h, q (P v w h) = m.pullPillow v w h := fun v w h => hqp 0 v w h
  have hsome : ∀ v, ∀ h : v ≠ (1 : Fin 4), q (P v 1 h) ≠ none := fun v h => by
    rw [(hqP v 1 h).trans (if_neg
      ((by decide : ∀ v : Fin 4, v ≠ 1 → ({v, 1} : Finset (Fin 4)) ≠ {2, 3}) v h))]
    simp
  have hnone : q (P 2 3 (by decide)) = none ∧ q (P 3 2 (by decide)) = none :=
    ⟨(hqP 2 3 (by decide)).trans (if_pos rfl),
      (hqP 3 2 (by decide)).trans (if_pos (by decide))⟩
  have hne : P 2 3 (by decide) ≠ P 3 2 (by decide) := fun e =>
    CuspVertex.opposite_ne hT' (P 2 3 (by decide)) e.symm
  obtain ⟨ν₂, a0, a1, a2, a3⟩ : ∃ ν : Perm (Fin 4), ν 0 = 2 ∧ ν 1 = 0 ∧ ν 2 = 1 ∧ ν 3 = 3 :=
    by decide +kernel
  obtain ⟨ν₃, b0, b1, b2, b3⟩ : ∃ ν : Perm (Fin 4), ν 0 = 3 ∧ ν 1 = 0 ∧ ν 2 = 1 ∧ ν 3 = 2 :=
    by decide +kernel
  set ε₂ := (Perm.sign (m.label 0 * ν₂) : ℤ)
  set ε₃ := (Perm.sign (m.label 0 * ν₃) : ℤ)
  let c₂ := -ε₂ * δ (m.pillow 0) (m.label 0 2) (m.label 0 0)
  let c₃ := -ε₃ * δ (m.pillow 0) (m.label 0 3) (m.label 0 0)
  let u : T'.CuspVertex → ℤ := fun x =>
    if x = P 2 3 (by decide) then c₂ else if x = P 3 2 (by decide) then c₃ else 0
  have hu : ∀ x, q x ≠ none → u x = 0 := fun x hx => by
    simp only [u]
    rw [if_neg (fun e : x = _ => hx (e ▸ hnone.1)), if_neg (fun e : x = _ => hx (e ▸ hnone.2))]
  have hb : T'.sideFlux (T'.vertexWeight u) ∈ T'.peripheralBoundaries := ⟨u, rfl⟩
  have hzero : δ - T'.sideFlux (T'.vertexWeight u) = 0 := by
    refine m.eq_zero_of_pillow (sub_mem hδ (peripheralBoundaries_le hT' hb)) (fun t a b => ?_) ?_ ?_
    · have hw : ∀ c, T'.vertexWeight u (m.keep t).1 a c = 0 := fun c => by
        unfold vertexWeight
        split_ifs with hac
        · exact hu _ (by rw [hq t a c hac]; simp)
        · rfl
      simp [hold, sideFlux, hw]
    · have h := sideFlux_eq_sign (T'.vertexWeight u) (m.pillow 0) (m.label 0 * ν₂)
      simp only [Perm.mul_apply, a0, a1, a2, a3,
        T'.vertexWeight_of_ne u _ ((m.label 0).injective.ne (by decide : (2 : Fin 4) ≠ 1)),
        T'.vertexWeight_of_ne u _ ((m.label 0).injective.ne (by decide : (2 : Fin 4) ≠ 3))] at h
      rw [show u (T'.vertexAt ⟨(m.pillow 0, m.label 0 2, m.label 0 1), _⟩) = 0 from
          hu _ (hsome 2 (by decide)),
        show u (T'.vertexAt ⟨(m.pillow 0, m.label 0 2, m.label 0 3), _⟩) = c₂ from if_pos rfl] at h
      show _ - T'.sideFlux _ _ _ _ = 0
      rw [h]
      simp only [c₂, ε₂]
      rcases Int.units_eq_one_or (Perm.sign (m.label 0 * ν₂)) with e | e <;> simp [e]
    · have h := sideFlux_eq_sign (T'.vertexWeight u) (m.pillow 0) (m.label 0 * ν₃)
      simp only [Perm.mul_apply, b0, b1, b2, b3,
        T'.vertexWeight_of_ne u _ ((m.label 0).injective.ne (by decide : (3 : Fin 4) ≠ 1)),
        T'.vertexWeight_of_ne u _ ((m.label 0).injective.ne (by decide : (3 : Fin 4) ≠ 2))] at h
      rw [show u (T'.vertexAt ⟨(m.pillow 0, m.label 0 3, m.label 0 1), _⟩) = 0 from
          hu _ (hsome 3 (by decide)),
        show u (T'.vertexAt ⟨(m.pillow 0, m.label 0 3, m.label 0 2), _⟩) = c₃ from
          (if_neg hne.symm).trans (if_pos rfl)] at h
      show _ - T'.sideFlux _ _ _ _ = 0
      rw [h]
      simp only [c₃, ε₃]
      rcases Int.units_eq_one_or (Perm.sign (m.label 0 * ν₃)) with e | e <;> simp [e]
  rw [sub_eq_zero.1 hzero]
  exact hb

/-- The copies of the common edge at the two sides of a face are the two halves. -/
theorem edge_cutCorner (p i : Fin 2) :
    CuspVertex.edge T' (m.cutCorner p i 0 1 (by decide)) =
      T'.edge (m.pillow p) (leadingEdge (m.label p)) := by
  have ha : ∀ v, v = 0 ∨ v = 1 → m.cutMap p i v ≠ (m.cutSide p i).2 := fun v hv => by
    rw [← m.cutMap_apex p i]
    refine (m.cutMap p i).injective.ne ?_
    have key : ∀ i : Fin 2, 0 ≠ cavityApex i ∧ 1 ≠ cavityApex i := by decide
    rcases hv with rfl | rfl
    · exact (key i).1
    · exact (key i).2
  refine (congrArg (CuspVertex.edge T') (vertexAt_gluingPerm (T := T')
    (m.keep (m.cutSide p i).1).1 _ _ _ (ha 0 (Or.inl rfl)) (ha 1 (Or.inr rfl))
    ((m.cutMap p i).injective.ne (by decide)))).trans ?_
  simp only [CuspVertex.edge_vertexAt, (m.glue_cutSide p i).1, (m.glue_cutSide p i).2,
    Perm.mul_apply, Perm.inv_def, symm_apply_apply]
  rfl

/-- **Every cycle after the move is homologous to one that restricts to a cycle.** -/
theorem exists_restriction (hT : T.IsOrientedIdeal) (hT' : T'.IsOrientedIdeal)
    {φ' : T'.Tet → Fin 4 → Fin 4 → ℤ} (hφ' : φ' ∈ T'.peripheralCycles) :
    ∃ ψ' ∈ T'.peripheralCycles, ψ' - φ' ∈ T'.peripheralBoundaries ∧
      ∃ ψ ∈ T.peripheralCycles, ∀ t a b, ψ' (m.keep t).1 a b = ψ t a b := by
  classical
  let excess (χ : T'.Tet → Fin 4 → Fin 4 → ℤ) (i : Fin 2) (v : Fin 4) : ℤ :=
    ∑ p, χ (m.keep (m.cutSide p i).1).1 (m.cutMap p i v) (m.cutSide p i).2
  let K₀ := m.cutCorner 0 0 0 1 (by decide)
  let K₁ := m.cutCorner 0 0 1 0 (by decide)
  have hK : K₀ ≠ K₁ := fun e => CuspVertex.opposite_ne hT' K₀ e.symm
  have hedge : ∀ v w, ∀ h : v ≠ w, (v = 0 ∧ w = 1 ∨ v = 1 ∧ w = 0) →
      m.cutCorner 1 0 v w h ≠ K₀ ∧ m.cutCorner 1 0 v w h ≠ K₁ := by
    intro v w h hvw
    have hsym : ∀ p, CuspVertex.edge T' (m.cutCorner p 0 1 0 (by decide)) =
        CuspVertex.edge T' (m.cutCorner p 0 0 1 (by decide)) := fun p =>
      CuspVertex.edge_opposite (m.cutCorner p 0 0 1 (by decide))
    have he : CuspVertex.edge T' (m.cutCorner 1 0 v w h) =
        T'.edge (m.pillow 1) (leadingEdge (m.label 1)) := by
      rcases hvw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact m.edge_cutCorner 1 0
      · exact (hsym 1).trans (m.edge_cutCorner 1 0)
    refine ⟨fun e => m.split ?_, fun e => m.split ?_⟩
    · rw [← he, e, ← m.edge_cutCorner 0 0]
    · rw [← he, e, ← m.edge_cutCorner 0 0]
      exact (hsym 0).symm
  obtain ⟨ε₀, hε₀, he₀⟩ := m.sum_flux_cutSide hT 0 (v := 0) (w := 1) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨ε₁, hε₁, he₁⟩ := m.sum_flux_cutSide hT 0 (v := 1) (w := 0) (Or.inr ⟨rfl, rfl⟩)
  let u : T'.CuspVertex → ℤ := fun x =>
    if x = K₀ then -ε₀ * excess φ' 0 0 else if x = K₁ then -ε₁ * excess φ' 0 1 else 0
  set ψ' := φ' + T'.sideFlux (T'.vertexWeight u) with hψ'
  have hb : T'.sideFlux (T'.vertexWeight u) ∈ T'.peripheralBoundaries := ⟨u, rfl⟩
  have hψ : ψ' ∈ T'.peripheralCycles := add_mem hφ' (peripheralBoundaries_le hT' hb)
  have hadd : ∀ i v, excess ψ' i v =
      excess φ' i v + excess (T'.sideFlux (T'.vertexWeight u)) i v := fun i v => by
    simp only [excess, hψ', Pi.add_apply, sum_add_distrib]
  have hfirst : ∀ v, v = 0 ∨ v = 1 → excess ψ' 0 v = 0 := by
    intro v hv
    rw [hadd]
    rcases hv with rfl | rfl
    · obtain ⟨hx0, hx1⟩ := hedge 0 1 (by decide) (Or.inl ⟨rfl, rfl⟩)
      have e : excess (T'.sideFlux (T'.vertexWeight u)) 0 0 = ε₀ * (-ε₀ * excess φ' 0 0 - 0) := by
        refine (he₀ u).trans ?_
        simp only [u]
        rw [if_pos rfl, if_neg hx0, if_neg hx1]
      rw [e]
      linear_combination -(excess φ' 0 0) * hε₀
    · obtain ⟨hx0, hx1⟩ := hedge 1 0 (by decide) (Or.inr ⟨rfl, rfl⟩)
      have e : excess (T'.sideFlux (T'.vertexWeight u)) 0 1 = ε₁ * (-ε₁ * excess φ' 0 1 - 0) := by
        refine (he₁ u).trans ?_
        simp only [u]
        rw [if_neg (show m.cutCorner 0 0 1 0 _ ≠ K₀ from hK.symm), if_pos rfl, if_neg hx0,
          if_neg hx1]
      rw [e]
      linear_combination -(excess φ' 0 1) * hε₁
  have hpillow : ∀ p i v, v ≠ cavityApex i →
      ψ' (m.keep (m.cutSide p i).1).1 (m.cutMap p i v) (m.cutSide p i).2 =
        -ψ' (m.pillow p) (m.label p v) (m.label p (cavityApex i)) := fun p i v hv => by
    have h := flux_neighbourSide hψ (m.pillow p) ((m.label p).injective.ne hv)
    obtain ⟨e1, e2⟩ := m.glue_pillow_outer p i
    simp only [e1, e2, Perm.mul_apply, Perm.inv_def, symm_apply_apply] at h
    exact h
  have hzero : ∀ i v, v ≠ cavityApex i → excess ψ' i v = 0 := by
    -- the fluxes into the cavity at one named vertex add up to zero
    have hinner : ∀ v o, o = 0 ∨ o = 1 →
        ψ' (m.pillow 0) (m.label 0 v) (m.label 0 o) +
          ψ' (m.pillow 1) (m.label 1 v) (m.label 1 o) = 0 := fun v o ho => by
      by_cases hv : v = o
      · rw [hv, hψ.1, hψ.1, add_zero]
      · have h := flux_neighbourSide hψ (m.pillow 0) ((m.label 0).injective.ne hv)
        obtain ⟨e1, e2⟩ := m.glue_pillow_inner 0 o ho
        simp only [e1, e2, Perm.mul_apply, Perm.inv_def, symm_apply_apply] at h
        change ψ' (m.pillow 1) (m.label 1 v) (m.label 1 o) = _ at h
        omega
    let out (v o : Fin 4) : ℤ :=
      ψ' (m.pillow 0) (m.label 0 v) (m.label 0 o) + ψ' (m.pillow 1) (m.label 1 v) (m.label 1 o)
    have hout : ∀ v, out v 2 + out v 3 = 0 := fun v => by
      have h0 := hψ.2.1 (m.pillow 0) (m.label 0 v)
      have h1 := hψ.2.1 (m.pillow 1) (m.label 1 v)
      rw [← Equiv.sum_comp (m.label 0), Fin.sum_univ_four] at h0
      rw [← Equiv.sum_comp (m.label 1), Fin.sum_univ_four] at h1
      have := hinner v 0 (Or.inl rfl); have := hinner v 1 (Or.inr rfl)
      simp only [out]
      omega
    have hex : ∀ i v, v ≠ cavityApex i → excess ψ' i v = -out v (cavityApex i) := fun i v hv => by
      simp only [excess, Fin.sum_univ_two, hpillow _ i v hv, out]
      ring
    have hdiag : ∀ v, out v v = 0 := fun v => by simp [out, hψ.1]
    intro i v hv
    fin_cases i
    · fin_cases v
      · exact hfirst 0 (Or.inl rfl)
      · exact hfirst 1 (Or.inr rfl)
      · have := hout 2; have := hdiag 2; have e := hex 0 2 (by decide)
        show excess ψ' 0 2 = 0
        simp only [cavityApex, Matrix.cons_val_zero] at e
        omega
      · exact absurd rfl hv
    · fin_cases v
      · have := hout 0; have e := hex 1 0 (by decide); have e0 := hex 0 0 (by decide)
        have := hfirst 0 (Or.inl rfl)
        show excess ψ' 1 0 = 0
        simp only [cavityApex, Matrix.cons_val_zero, Matrix.cons_val_one] at e e0
        omega
      · have := hout 1; have e := hex 1 1 (by decide); have e0 := hex 0 1 (by decide)
        have := hfirst 1 (Or.inr rfl)
        show excess ψ' 1 1 = 0
        simp only [cavityApex, Matrix.cons_val_zero, Matrix.cons_val_one] at e e0
        omega
      · exact absurd rfl hv
      · have := hout 3; have := hdiag 3; have e := hex 1 3 (by decide)
        show excess ψ' 1 3 = 0
        simp only [cavityApex, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e
        omega
  refine ⟨ψ', hψ, by rw [hψ', add_sub_cancel_left]; exact hb,
    fun t a b => ψ' (m.keep t).1 a b, ?_, fun _ _ _ => rfl⟩
  refine mem_peripheralCycles_of_glue hT.1 (fun t a => hψ.1 _ a) (fun t a => hψ.2.1 _ a)
    fun t b a hab => ?_
  rcases m.cut_or_glue_keep t b with ⟨p, i, hpi⟩ | ⟨hn, hg⟩
  · obtain rfl : t = (m.cutSide p i).1 := congrArg Prod.fst hpi
    obtain rfl : b = (m.cutSide p i).2 := congrArg Prod.snd hpi
    obtain ⟨v, rfl⟩ := (m.cutMap p i).surjective a
    have h := hzero i v (fun e => hab (by rw [e, cutMap_apex]))
    simp only [excess, Fin.sum_univ_two] at h
    simp only [m.neighbourSide_cutSide, ← Perm.mul_apply, m.gluingPerm_cutSide]
    fin_cases p
    · show ψ' (m.keep (m.cutSide 1 i).1).1 _ _ = -ψ' (m.keep (m.cutSide 0 i).1).1 _ _
      exact eq_neg_of_add_eq_zero_right h
    · show ψ' (m.keep (m.cutSide 0 i).1).1 _ _ = -ψ' (m.keep (m.cutSide 1 i).1).1 _ _
      exact eq_neg_of_add_eq_zero_left h
  · have h := flux_neighbourSide hψ (m.keep t).1 hab
    simpa only [hn, hg] using h

/-- **The move identifies the peripheral homology groups.** -/
theorem existsUnique_identifies (hT : T.IsOrientedIdeal) (hT' : T'.IsOrientedIdeal) :
    (∀ x, ∃! x', m.Identifies x x') ∧ ∀ x', ∃! x, m.Identifies x x' := by
  have huniq : ∀ (φ ψ : T.peripheralCycles) (φ' ψ' : T'.peripheralCycles),
      (∀ t a b, φ'.1 (m.keep t).1 a b = φ.1 t a b) →
      (∀ t a b, ψ'.1 (m.keep t).1 a b = ψ.1 t a b) →
      (((φ' : T'.PeripheralHomology) = (ψ' : T'.PeripheralHomology)) ↔
        ((φ : T.PeripheralHomology) = (ψ : T.PeripheralHomology))) := by
    intro φ ψ φ' ψ' hφ hψ
    constructor <;> intro e <;>
      refine QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 ?_) <;>
      have hb := AddSubgroup.mem_addSubgroupOf.1 (QuotientAddGroup.eq.1 e)
    · exact m.mem_peripheralBoundaries_of_agree hT (-φ + ψ).2 hb fun t a b => by
        simp [hφ, hψ]
    · obtain ⟨β, hβ, hagree⟩ := m.exists_boundary_extension hb
      have hv := m.mem_peripheralBoundaries_of_vanish hT'
        (sub_mem (-φ' + ψ').2 (peripheralBoundaries_le hT' hβ)) fun t a b => by
          simp [hagree, hφ, hψ]
      exact sub_add_cancel (-φ' + ψ').1 β ▸ add_mem hv hβ
  constructor
  · intro x
    obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨_, ⟨φ, ⟨m.extendFlux φ.1, m.extendFlux_mem hT'.1 φ.2⟩, rfl, rfl,
      fun t a b => m.extendFlux_keep φ.1 t a b⟩, ?_⟩
    rintro y ⟨ψ, ψ', hψ, rfl, h⟩
    exact (huniq ψ φ ψ' _ h (fun t a b => m.extendFlux_keep φ.1 t a b)).2 hψ
  · intro x'
    obtain ⟨φ', rfl⟩ := QuotientAddGroup.mk_surjective x'
    obtain ⟨ψ', hψ', hb, ψ, hψ, h⟩ := m.exists_restriction hT hT' φ'.2
    have hcl : ((⟨ψ', hψ'⟩ : T'.peripheralCycles) : T'.PeripheralHomology) = φ' :=
      QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 (by
        rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, show -ψ' + φ'.1 = -(ψ' - φ'.1) by abel]
        exact neg_mem hb))
    refine ⟨((⟨ψ, hψ⟩ : T.peripheralCycles) : T.PeripheralHomology),
      ⟨⟨ψ, hψ⟩, ⟨ψ', hψ'⟩, rfl, hcl, h⟩, ?_⟩
    rintro y ⟨χ, χ', rfl, hχ', hc⟩
    exact (huniq χ ⟨ψ, hψ⟩ χ' ⟨ψ', hψ'⟩ hc h).1 (hχ'.trans hcl.symm)

end ZeroTwoMove

end TuraevViro.GluedTetrahedra

end
