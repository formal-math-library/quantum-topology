/-
Homology of the protected stabilisers against that of the stabiliser of the relator.
-/
import Canon.Lemmas.StableMappingClass.Boundaries.Groups
import Canon.Lemmas.StableMappingClass.Stability.Step
import Canon.Lemmas.StableMappingClass.Torelli.HandleEmbedding

/-!
# Surfaces with several boundary circles against those with one

If fixing the last loop is an isomorphism on homology in a range for every number of protected
handles, then so is the inclusion of every protected stabiliser in the stabiliser of the relator:
protecting one handle more is conjugate to fixing the last loop.  The extension by a handle in
front is conjugate to that by a last handle, so the two agree on homology.

## Main results

* `StableMappingClass.Boundaries.bijective_protectedIncl`: the inclusions.
* `StableMappingClass.Boundaries.trivialMap_stabExt_front`: a handle in front and a last handle.
-/

open scoped commutatorElement

namespace StableMappingClass.Boundaries

open CategoryTheory groupHomology Surface.Johnson GroupStability

noncomputable section

variable {g g' k k' n : ℕ}

/-- Homomorphisms induce maps that compose. -/
theorem trivialMap_comp {L G M : Type} [Group L] [Group G] [Group M] (φ : L →* G) (ψ : G →* M)
    (j : ℕ) : trivialMap (ψ.comp φ) j = trivialMap φ j ≫ trivialMap ψ j :=
  (map_map_eq φ ψ (trivialHom φ) (trivialHom ψ) (trivialHom (ψ.comp φ)) (fun _ => rfl) j).symm

/-- An isomorphism of groups induces bijections. -/
theorem bijective_trivialMap_mulEquiv {L G : Type} [Group L] [Group G] (e : L ≃* G) (j : ℕ) :
    Function.Bijective (trivialMap e.toMonoidHom j) := by
  have hid : ∀ {M : Type} [Group M], trivialMap (MonoidHom.id M) j =
      𝟙 (groupHomology (Rep.trivial ℤ M ℤ) j) :=
    fun {M} _ => (map_congr rfl rfl j).trans (map_id j)
  have h₁ : trivialMap e.toMonoidHom j ≫ trivialMap e.symm.toMonoidHom j = 𝟙 _ := by
    rw [← trivialMap_comp, show e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id L from
      MonoidHom.ext e.symm_apply_apply]
    exact hid
  have h₂ : trivialMap e.symm.toMonoidHom j ≫ trivialMap e.toMonoidHom j = 𝟙 _ := by
    rw [← trivialMap_comp, show e.toMonoidHom.comp e.symm.toMonoidHom = MonoidHom.id G from
      MonoidHom.ext e.apply_symm_apply]
    exact hid
  exact Function.bijective_iff_has_inverse.2 ⟨trivialMap e.symm.toMonoidHom j,
    fun x => congrArg (fun f => f.hom x) h₁, fun x => congrArg (fun f => f.hom x) h₂⟩

/-- Conjugating a homomorphism by an element of its target does not change the induced map. -/
theorem trivialMap_conj {L G : Type} [Group L] [Group G] (φ : L →* G) (h : G) (j : ℕ) :
    trivialMap ((MulAut.conj h).toMonoidHom.comp φ) j = trivialMap φ j := by
  have h' : trivialMap (MulAut.conj h).toMonoidHom j = 𝟙 _ := by
    refine (map_congr rfl ?_ j).trans ((map_conjHom h j (Rep.trivial ℤ G ℤ)).trans (map_id j))
    refine LinearMap.ext fun a => ?_
    rfl
  rw [trivialMap_comp, h', Category.comp_id]

/-! ### The inclusions and extensions -/

variable (g k) in
/-- The inclusion of the protected stabiliser in the stabiliser of the relator. -/
def protectedIncl : protectedStabilizer g k →* wordStabilizer g :=
  Subgroup.inclusion inf_le_left

/-- The inclusion of the subgroup fixing also the last loop. -/
def lastIncl (n k : ℕ) : lastStabilizer n k →* protectedStabilizer (n + 1) k :=
  Subgroup.inclusion lastStabilizer_le

/-- The extension sends protected stabilisers into protected stabilisers when each protected
handle of the target is passed over or comes from a protected handle. -/
theorem ext_mem_protectedStabilizer (T : Fin g ↪o Fin g')
    (hT : ∀ j : Fin g, (T j : ℕ) < k' → (j : ℕ) < k)
    {θ : MulAut (FreeGroup (Fin g ⊕ Fin g))} (hθ : θ ∈ protectedStabilizer g k) :
    Handles.ext T θ ∈ protectedStabilizer g' k' := by
  obtain ⟨hw, ha⟩ := mem_protectedStabilizer.1 hθ
  refine mem_protectedStabilizer.2 ⟨Handles.ext_mem_wordStabilizer T hw, fun i hi => ?_⟩
  by_cases h : i ∈ Set.range T
  · obtain ⟨j, rfl⟩ := h
    rw [Handles.ext_apply, show genA (T j) = FreeGroup.of (Sum.map T T (Sum.inl j)) from rfl,
      Handles.extHom_of_map, MulEquiv.coe_toMonoidHom, ha j (hT j hi), Handles.incl_of,
      Handles.inclGen]
    group
  · exact Handles.ext_of_notMem T θ (x := Sum.inl i) h

/-- The extension between protected stabilisers. -/
def protectedExt (T : Fin g ↪o Fin g') (hT : ∀ j : Fin g, (T j : ℕ) < k' → (j : ℕ) < k) :
    protectedStabilizer g k →* protectedStabilizer g' k' :=
  ((Handles.ext T).comp (protectedStabilizer g k).subtype).codRestrict _
    fun θ => ext_mem_protectedStabilizer T hT θ.2

/-- Inclusions and extensions commute. -/
theorem protectedIncl_comp_protectedExt (T : Fin g ↪o Fin g')
    (hT : ∀ j : Fin g, (T j : ℕ) < k' → (j : ℕ) < k) :
    (protectedIncl g' k').comp (protectedExt T hT) = (Handles.stabExt T).comp (protectedIncl g k) :=
  rfl

/-- A map with bijective inclusions before and after it is bijective if the map of stabilisers
of the relators is. -/
theorem bijective_protectedExt (T : Fin g ↪o Fin g')
    (hT : ∀ j : Fin g, (T j : ℕ) < k' → (j : ℕ) < k) {q : ℕ}
    (hw : Function.Bijective (trivialMap (Handles.stabExt T) q))
    (hs : Function.Bijective (trivialMap (protectedIncl g k) q))
    (ht : Function.Bijective (trivialMap (protectedIncl g' k') q)) :
    Function.Bijective (trivialMap (protectedExt T hT) q) := by
  have h : trivialMap (protectedExt T hT) q ≫ trivialMap (protectedIncl g' k') q =
      trivialMap (protectedIncl g k) q ≫ trivialMap (Handles.stabExt T) q := by
    rw [← trivialMap_comp, ← trivialMap_comp, protectedIncl_comp_protectedExt]
  have hb := hw.comp hs
  rw [show (⇑(trivialMap (Handles.stabExt T) q).hom ∘ ⇑(trivialMap (protectedIncl g k) q).hom) =
      ⇑(trivialMap (protectedIncl g' k') q).hom ∘ ⇑(trivialMap (protectedExt T hT) q).hom from
    funext fun x => (congrArg (fun f => f.hom x) h).symm] at hb
  exact (Function.Bijective.of_comp_iff' ht _).1 hb

/-- With no protected handle the inclusion is the identity. -/
theorem bijective_protectedIncl_zero (g q : ℕ) :
    Function.Bijective (trivialMap (protectedIncl g 0) q) :=
  bijective_trivialMap_mulEquiv (MulEquiv.subgroupCongr protectedStabilizer_zero) q

/-- **Surfaces with several circles.**  If fixing the last loop is an isomorphism in a range, so
is the inclusion of every protected stabiliser in the stabiliser of the relator. -/
theorem bijective_protectedIncl (f : ℕ → ℕ)
    (hlast : ∀ q k n, k ≤ n → f q + 2 * k ≤ 2 * n + 1 →
      Function.Bijective (trivialMap (lastIncl n k) q))
    (q : ℕ) : ∀ k g, k ≤ g → f q + 2 * k ≤ 2 * g + 1 →
      Function.Bijective (trivialMap (protectedIncl g k) q) := by
  intro k
  induction k with
  | zero => exact fun g _ _ => bijective_protectedIncl_zero g q
  | succ k ih =>
    intro g hk hf
    obtain ⟨n, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
    obtain ⟨ψ, hψ, hconj⟩ := exists_conj_lastStabilizer (n := n) (k := k) (by omega)
    let c : lastStabilizer n k →* protectedStabilizer (n + 1) (k + 1) :=
      ((MulAut.conj ψ).toMonoidHom.comp (lastStabilizer n k).subtype).codRestrict _
        fun θ => (hconj θ).2 θ.2
    have hc : Function.Bijective c := by
      refine ⟨fun x y h => Subtype.ext ((MulAut.conj ψ).injective (congrArg Subtype.val h)),
        fun y => ?_⟩
      refine ⟨⟨ψ⁻¹ * y * ψ, (hconj _).1 ?_⟩, Subtype.ext ?_⟩
      · rw [show ψ * (ψ⁻¹ * y * ψ) * ψ⁻¹ = (y : MulAut (FreeGroup (Fin (n + 1) ⊕ Fin (n + 1))))
          by group]
        exact y.2
      · change ψ * (ψ⁻¹ * y * ψ) * ψ⁻¹ = _
        group
    have hcomp : (protectedIncl (n + 1) (k + 1)).comp c =
        (MulAut.conj (⟨ψ, hψ.1⟩ : wordStabilizer (n + 1))).toMonoidHom.comp
          ((protectedIncl (n + 1) k).comp (lastIncl n k)) :=
      MonoidHom.ext fun _ => Subtype.ext rfl
    have h := congrArg (trivialMap · q) hcomp
    simp only [trivialMap_conj] at h
    rw [trivialMap_comp, trivialMap_comp] at h
    have hb := (ih (n + 1) (by omega) (by omega)).comp (hlast q k n (by omega) (by omega))
    rw [show ⇑(trivialMap (protectedIncl (n + 1) k) q).hom ∘ ⇑(trivialMap (lastIncl n k) q).hom =
        ⇑(trivialMap (protectedIncl (n + 1) (k + 1)) q).hom ∘ ⇑(trivialMap c q).hom from
      funext fun x => (congrArg (fun f => f.hom x) h).symm] at hb
    exact (Function.Bijective.of_comp_iff _
      (bijective_trivialMap_mulEquiv (MulEquiv.ofBijective c hc) q)).1 hb

/-! ### A handle in front -/

variable (g) in
/-- The choice of all handles but the first. -/
abbrev frontEmb : Fin g ↪o Fin (g + 1) := Fin.succOrderEmb g

variable (g) in
/-- The choice of all handles but the last. -/
abbrev backEmb : Fin g ↪o Fin (g + 1) := Fin.castSuccOrderEmb

/-- Only the first handle is passed over in front. -/
theorem skip_frontEmb (m : ℕ) (hm : m ≤ g) :
    Handles.skip (frontEmb g) (m + 1) = Handles.comm 0 := by
  induction m with
  | zero =>
    have h := Handles.skip_succ_of_notMem (frontEmb g) (m := (0 : Fin (g + 1)))
      (by rintro ⟨j, hj⟩; exact Fin.succ_ne_zero j hj)
    simpa using h
  | succ m ih =>
    have h := Handles.skip_succ_of_mem (frontEmb g) (m := (⟨m + 1, by omega⟩ : Fin (g + 1)))
      ⟨⟨m, by omega⟩, rfl⟩
    exact h.trans (ih (by omega))

/-- Nothing is passed over before a handle at the back. -/
theorem skip_backEmb (m : ℕ) (hm : m ≤ g) : Handles.skip (backEmb g) m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Handles.skip_succ_of_mem (backEmb g) (m := (⟨m, by omega⟩ : Fin (g + 1)))
      ⟨⟨m, by omega⟩, rfl⟩
    exact h.trans (ih (by omega))

/-- The cyclic exchange that carries the last handle to the front. -/
theorem exists_cycleHandles (g : ℕ) : ∃ ψ ∈ wordStabilizer (g + 1),
    (∀ y : Fin g ⊕ Fin g, ψ (Handles.inclGen (backEmb g) y) = Handles.inclGen (frontEmb g) y) ∧
      ψ (genA (Fin.last g)) = genA 0 ∧ ψ (genB (Fin.last g)) = genB 0 := by
  let d : Fin (g + 1) → FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) := fun j => ⁅genA j, genB j⁆
  let gen : (Fin (g + 1) → Fin (g + 1) ⊕ Fin (g + 1)) → Fin (g + 1) →
      FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) := fun s =>
    Fin.lastCases (FreeGroup.of (s 0)) fun i => d 0 * FreeGroup.of (s i.succ) * (d 0)⁻¹
  let gen' : (Fin (g + 1) → Fin (g + 1) ⊕ Fin (g + 1)) → Fin (g + 1) →
      FreeGroup (Fin (g + 1) ⊕ Fin (g + 1)) := fun s =>
    Fin.cases (FreeGroup.of (s (Fin.last g)))
      fun i => (d (Fin.last g))⁻¹ * FreeGroup.of (s i.castSucc) * d (Fin.last g)
  let f := Sum.elim (gen Sum.inl) (gen Sum.inr)
  let f' := Sum.elim (gen' Sum.inl) (gen' Sum.inr)
  let ψ := autOfImages f f'
    (fun x => by
      rcases x with j | j <;> induction j using Fin.lastCases <;>
        simp [f, f', gen, gen', d, map_commutatorElement, mul_assoc]
      all_goals simp [commutatorElement_def, mul_assoc])
    (fun x => by
      rcases x with j | j <;> induction j using Fin.cases <;>
        simp [f, f', gen, gen', d, map_commutatorElement, mul_assoc]
      all_goals simp [commutatorElement_def, mul_assoc])
  have ha : ψ (genA (Fin.last g)) = genA 0 := by simp [ψ, f, gen]
  have hb : ψ (genB (Fin.last g)) = genB 0 := by simp [ψ, f, gen]
  have hincl : ∀ y, ψ (Handles.inclGen (backEmb g) y) = Handles.inclGen (frontEmb g) y :=
      fun y => by
    rcases y with i | i <;>
      simp [Handles.inclGen, skip_backEmb _ i.isLt.le, skip_frontEmb _ i.isLt.le, ψ, f, gen, d]
  refine ⟨ψ, ?_, hincl, ha, hb⟩
  have hψincl : ∀ a, ψ (Handles.incl (backEmb g) a) = Handles.incl (frontEmb g) a := fun a => by
    suffices ψ.toMonoidHom.comp (Handles.incl (backEmb g)) = Handles.incl (frontEmb g) from
      DFunLike.congr_fun this a
    exact FreeGroup.ext_hom _ _ fun y => by simpa using hincl y
  have hskipf : Handles.skip (frontEmb g) (g + 1) = Handles.comm 0 := skip_frontEmb g le_rfl
  have hskipb : Handles.skip (backEmb g) (g + 1) = Handles.comm (Fin.last g) := by
    have h := Handles.skip_succ_of_notMem (backEmb g) (m := Fin.last g)
      (by rintro ⟨j, hj⟩; exact (Fin.castSucc_lt_last j).ne hj)
    rw [Fin.val_last, skip_backEmb g le_rfl, one_mul] at h
    exact h
  rw [MulAction.mem_stabilizer_iff, MulAut.smul_def, ← Handles.prefixWord_self]
  conv_lhs => rw [Handles.prefixWord_eq (backEmb g) _ le_rfl, map_mul, hψincl, hskipb,
    Handles.countBelow_self, map_commutatorElement, ha, hb]
  rw [Handles.prefixWord_eq (frontEmb g) _ le_rfl, hskipf, Handles.countBelow_self]

/-- The extensions by a handle in front and at the back agree on homology. -/
theorem trivialMap_stabExt_front (g q : ℕ) :
    trivialMap (Handles.stabExt (frontEmb g)) q = trivialMap (Handles.stabExt (backEmb g)) q := by
  obtain ⟨ψ, hψ, hincl, ha, hb⟩ := exists_cycleHandles g
  have h : Handles.stabExt (frontEmb g) =
      (MulAut.conj (⟨ψ, hψ⟩ : wordStabilizer (g + 1))).toMonoidHom.comp
      (Handles.stabExt (backEmb g)) := by
    refine MonoidHom.ext fun θ => Subtype.ext ?_
    change Handles.ext (frontEmb g) θ = ψ * Handles.ext (backEmb g) θ * ψ⁻¹
    have hinv : ∀ a, ψ⁻¹ (ψ a) = a := fun a => by
      rw [← MulAut.mul_apply, inv_mul_cancel, MulAut.one_apply]
    refine (Handles.eq_ext (frontEmb g) (fun y => ?_) fun x hx => ?_).symm
    · rw [MulAut.mul_apply, MulAut.mul_apply, ← hincl, hinv, ← Handles.incl_of, Handles.ext_incl]
      suffices ψ.toMonoidHom.comp (Handles.incl (backEmb g)) = Handles.incl (frontEmb g) from
        DFunLike.congr_fun this _
      exact FreeGroup.ext_hom _ _ fun z => by simpa using hincl z
    · have h0 : Sum.elim id id x = 0 := by
        by_contra h
        obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 h
        exact hx ⟨j, hj⟩
      have hlast : Fin.last g ∉ Set.range (backEmb g) := by
        rintro ⟨j, hj⟩; exact (Fin.castSucc_lt_last j).ne hj
      rcases x with j | j <;> obtain rfl : j = 0 := h0
      · conv_lhs => rw [show FreeGroup.of (Sum.inl 0) = ψ (genA (Fin.last g)) from ha.symm,
          MulAut.mul_apply, MulAut.mul_apply, hinv,
          Handles.ext_of_notMem _ _ (x := Sum.inl (Fin.last g)) hlast]
        exact ha
      · conv_lhs => rw [show FreeGroup.of (Sum.inr 0) = ψ (genB (Fin.last g)) from hb.symm,
          MulAut.mul_apply, MulAut.mul_apply, hinv,
          Handles.ext_of_notMem _ _ (x := Sum.inr (Fin.last g)) hlast]
        exact hb
  rw [h, trivialMap_conj]

end

end StableMappingClass.Boundaries
