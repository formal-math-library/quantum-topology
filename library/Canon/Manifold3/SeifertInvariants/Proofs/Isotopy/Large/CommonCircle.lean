/-
A common circle of two vertical tori runs along the fibres.
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.TubeClasses
import Canon.Lemmas.NormalSurfaces.SeifertClass.FibreClass
import Canon.Lemmas.Manifold3.SeifertIsotopy.TorusGroup
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Large.Tori

/-!
# The slope of a common circle of two vertical tori

On a vertical torus the second circles are fibres of regular points, so their class is the fibre
class. If two vertical tori with one fibre class up to sign have a common circle that is not along
the fibres of one of them, the circle and the fibre span a subgroup of finite index in both
groups, so the tori are commensurable.

## Main results

* `Manifold3.SeifertIsotopy.IsVerticalTorus.isFibreClass`: the class of the second circles.
* `Manifold3.SeifertIsotopy.degree_fst_eq_zero_of_not_areCommensurable`: the slope.
-/

open Set Function Topology FundamentalGroup
open NormalSurfaces.SeifertClass

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M]

/-- A vertical torus is embedded. -/
theorem IsVerticalTorus.injective {S : SeifertFibration M} {τ : C(Circle × Circle, M)}
    (h : IsVerticalTorus S τ) : Injective τ := by
  obtain ⟨c, hc, hcτ⟩ := h.exists_collar
  intro p q hpq
  rw [← hcτ, ← hcτ] at hpq
  exact (Prod.ext_iff.1 (hc.injective hpq)).1

/-- The positive class of the circle is the class of the identity. -/
theorem positiveGenerator_one_eq :
    Circle.positiveGenerator 1 = circleClass (ContinuousMap.id Circle) :=
  (Circle.eq_positiveGenerator Circle.fundamentalGroupEquiv_circleClass_id).symm

/-- A map of the circle carries the positive class to its class. -/
theorem map_positiveGenerator_one {X : Type*} [TopologicalSpace X] (f : C(Circle, X)) :
    FundamentalGroup.map f 1 (Circle.positiveGenerator 1) = circleClass f := by
  rw [positiveGenerator_one_eq]
  rfl

/-- The second circle through a point of the torus. -/
def verticalCircle (p : Circle × Circle) : C(Circle, Circle × Circle) :=
  ⟨fun θ => (p.1, θ * p.2), by fun_prop⟩

/-- The second circle has the class `(0, 1)`. -/
theorem mapOfEq_verticalCircle (p : Circle × Circle) (h : verticalCircle p 1 = p) :
    mapOfEq (verticalCircle p) h (Circle.positiveGenerator 1) = torusClass p 0 1 := by
  obtain ⟨u, v⟩ := p
  refine (torusEquiv u v).injective ?_
  rw [torusEquiv_torusClass (u, v) 0 1]
  have key : ∀ (π : C(Circle × Circle, Circle)) (w : Circle) (hw : π (u, v) = w),
      Circle.fundamentalGroupEquiv w (mapOfEq π hw
        (mapOfEq (verticalCircle (u, v)) h (Circle.positiveGenerator 1))) =
        Multiplicative.ofAdd (Circle.degree (π.comp (verticalCircle (u, v)))) := by
    intro π w hw
    rw [mapOfEq_mapOfEq π _ h hw]
    have e : (π.comp (verticalCircle (u, v))) 1 = w := (congrArg π h).trans hw
    subst e
    rw [mapOfEq_rfl, Circle.fundamentalGroupEquiv_map,
      Circle.fundamentalGroupEquiv_positiveGenerator, ← ofAdd_zsmul, smul_eq_mul, mul_one]
  refine Prod.ext ((torusEquiv_fst u v _).trans ?_) ((torusEquiv_snd u v _).trans ?_)
  · exact ((congrArg _ (mapOfEq_rfl _ _).symm).trans
      (key ContinuousMap.fst u rfl)).trans (congrArg _ (Circle.degree_const u))
  refine ((congrArg _ (mapOfEq_rfl _ _).symm).trans
      (key ContinuousMap.snd v rfl)).trans (congrArg _ ?_)
  rw [show ContinuousMap.snd.comp (verticalCircle (u, v)) =
    ⟨fun θ => θ ^ (1 : ℤ) * v, by fun_prop⟩ from ContinuousMap.ext fun θ => by
      simp [verticalCircle]]
  have := Circle.degree_zpow_mul_zpow ⟨fun z : Circle => z, continuous_id⟩
    (ContinuousMap.const Circle v) 1 1
  simpa [Circle.degree_const, show (⟨fun z => z, continuous_id⟩ : C(Circle, Circle)) =
    ContinuousMap.id Circle from rfl, Circle.degree_id] using this

/-- **The class of the second circles.** It is a fibre class at each of their points. -/
theorem IsVerticalTorus.isFibreClass {S : SeifertFibration M} {τ : C(Circle × Circle, M)}
    (h : IsVerticalTorus S τ) (p : Circle × Circle) :
    IsFibreClass S (FundamentalGroup.map τ p (torusClass p 0 1)) := by
  obtain ⟨φ, hφ, _, ⟨b, rfl⟩, hb⟩ := h.regular p
  obtain ⟨a, ha⟩ := hφ.mem_range b (S.fibreMk_eq_iff.1 hb)
  have hinj : Injective (orbit 0 1 a) := fun θ η e => by
    simpa [orbit, tubeAct] using congrArg Prod.snd e
  have hemb : IsEmbedding fun η => φ (orbit 0 1 a η) := hφ.isOpenEmbedding.isEmbedding.comp
    ((orbit 0 1 a).continuous.isClosedEmbedding hinj).isEmbedding
  have hv1 : verticalCircle p 1 = p := by simp [verticalCircle]
  have hmem : ∀ θ, τ (verticalCircle p θ) ∈ range fun η => φ (orbit 0 1 a η) := fun θ => by
    have hcl := h.fibre p.1
    have hp : τ p ∈ range fun v => τ (p.1, v) := ⟨p.2, rfl⟩
    obtain ⟨y, hy⟩ := hcl
    have h1 : S.fibres.r (τ p) y := (Set.ext_iff.1 hy _).1 hp
    have h2 : S.fibres.r (τ (verticalCircle p θ)) y := by
      have : τ (verticalCircle p θ) ∈ range fun v => τ (p.1, v) := ⟨θ * p.2, rfl⟩
      exact (Set.ext_iff.1 hy _).1 this
    have h3 : S.fibres.r (φ a) (τ (verticalCircle p θ)) := by
      rw [ha]
      exact S.fibres.trans h1 (S.fibres.symm h2)
    obtain ⟨η, hη⟩ := (hφ.rel_iff _ _).1 h3
    exact ⟨η, hη.symm⟩
  let e := hemb.toHomeomorph
  let s : C(Circle, Circle) :=
    ⟨fun θ => e.symm ⟨_, hmem θ⟩, e.symm.continuous.comp
      ((τ.continuous.comp (verticalCircle p).continuous).subtype_mk hmem)⟩
  have hs : ∀ θ, φ (orbit 0 1 a (s θ)) = τ (verticalCircle p θ) := fun θ =>
    congrArg Subtype.val (e.apply_symm_apply ⟨_, hmem θ⟩)
  have hsi : Injective s := fun θ η hθ => by
    have := h.injective ((hs θ).symm.trans ((by rw [hθ]) : _ = _) |>.trans (hs η))
    simpa [verticalCircle] using this
  have hs1 : s 1 = 1 := hinj (hφ.isOpenEmbedding.injective (by
    rw [hs, hv1, orbit_one, ha]))
  have key : FundamentalGroup.map τ p (torusClass p 0 1) =
      mapOfEq ((tubeMap hφ).comp (orbit 0 1 a)) ((congrArg φ orbit_one).trans ha)
        (mapOfEq s hs1 (Circle.positiveGenerator 1)) := by
    rw [← mapOfEq_verticalCircle p hv1, ← mapOfEq_rfl τ]
    refine (mapOfEq_mapOfEq τ _ hv1 rfl _).trans ?_
    refine Eq.trans ?_ (mapOfEq_mapOfEq _ s hs1 _ _).symm
    exact mapOfEq_congr (ContinuousMap.ext fun θ => (hs θ).symm) _ _ _
  have hd := isFibreClass_orbit hφ ha
  rcases mapOfEq_positiveGenerator_of_injective s hsi hs1 with hg | hg
  · rw [key, hg]
    exact hd
  · rw [key, hg, map_inv]
    exact hd.inv

/-- A class of non-zero first winding number and `(0, 1)` span a subgroup of finite index. -/
theorem index_closure_torusClass_ne_zero (p : Circle × Circle) {k l : ℤ} (hk : k ≠ 0) :
    (Subgroup.closure {torusClass p k l, torusClass p 0 1}).index ≠ 0 := by
  have : NeZero k.natAbs := ⟨Int.natAbs_ne_zero.2 hk⟩
  let χ : FundamentalGroup (Circle × Circle) p →* Multiplicative (ZMod k.natAbs) :=
    ((AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod k.natAbs))).comp
      (MonoidHom.fst (Multiplicative ℤ) (Multiplicative ℤ))).comp (torusEquiv p.1 p.2).toMonoidHom
  have hle : χ.ker ≤ Subgroup.closure {torusClass p k l, torusClass p 0 1} := fun z hz => by
    obtain ⟨m, n, rfl⟩ := exists_eq_torusClass p z
    have hm : (k.natAbs : ℤ) ∣ m := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd m k.natAbs).1 ?_
      have h' : Multiplicative.ofAdd
          (((Multiplicative.toAdd ((torusEquiv p.1 p.2) (torusClass p m n)).1) : ℤ) :
            ZMod k.natAbs) = 1 := hz
      rw [torusEquiv_torusClass] at h'
      simpa using h'
    obtain ⟨c, rfl⟩ := Int.natAbs_dvd.1 hm
    have e : torusClass p (k * c) n = torusClass p k l ^ c * torusClass p 0 1 ^ (n - c * l) := by
      rw [torusClass_zpow, torusClass_zpow, torusClass_mul]
      congr 1 <;> ring
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
      (Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) _)
  refine ne_zero_of_dvd_ne_zero ?_ (Subgroup.index_dvd_of_le hle)
  rw [Subgroup.index_ker]
  exact Nat.card_pos.ne'

/-- Commensurable images at one point make two tori commensurable. -/
theorem areCommensurable_of_mapOfEq {τ σ : C(Circle × Circle, M)} {p p' : Circle × Circle}
    (hp : σ p' = τ p) (h : Subgroup.Commensurable (FundamentalGroup.map τ p).range
      (mapOfEq σ hp).range) : AreCommensurable τ σ := by
  have aux : ∀ (x : M) (e : σ p' = x) (G : Subgroup (FundamentalGroup M x)),
      Subgroup.Commensurable G (mapOfEq σ e).range →
      ∃ γ : Path x (σ p'), Subgroup.Commensurable
        (G.map (fundamentalGroupMulEquivOfPath γ).toMonoidHom)
        (FundamentalGroup.map σ p').range := by
    intro x e G hG
    subst e
    refine ⟨Path.refl _, ?_⟩
    rw [show mapOfEq σ (rfl : σ p' = σ p') = FundamentalGroup.map σ p' from
      MonoidHom.ext fun u => mapOfEq_rfl σ u] at hG
    have hid : (fundamentalGroupMulEquivOfPath (Path.refl (σ p'))).toMonoidHom =
        MonoidHom.id _ := MonoidHom.ext fun u => fundamentalGroupMulEquivOfPath_refl u
    rw [hid, Subgroup.map_id]
    exact hG
  obtain ⟨γ, hγ⟩ := aux (τ p) hp _ h
  exact ⟨p, p', γ, hγ⟩

/-- **The slope.** A common circle of two tori, injective on groups and not commensurable, whose
second circles have one class up to sign, has null first degree in both. -/
theorem degree_fst_eq_zero_of_not_areCommensurable {τ σ : C(Circle × Circle, M)}
    (hτ : ∀ p, Injective (FundamentalGroup.map τ p))
    (hσ : ∀ p, Injective (FundamentalGroup.map σ p)) (hn : ¬AreCommensurable τ σ)
    (a b : C(Circle, Circle × Circle)) (hab : τ.comp a = σ.comp b)
    (hd : ∀ h : σ (b 1) = τ (a 1),
      mapOfEq σ h (torusClass (b 1) 0 1) = FundamentalGroup.map τ (a 1) (torusClass (a 1) 0 1) ∨
      mapOfEq σ h (torusClass (b 1) 0 1) =
        (FundamentalGroup.map τ (a 1) (torusClass (a 1) 0 1))⁻¹) :
    Circle.degree (ContinuousMap.fst.comp a) = 0 ∧
      Circle.degree (ContinuousMap.fst.comp b) = 0 := by
  have hx : σ (b 1) = τ (a 1) := (congrArg (fun f : C(Circle, M) => f 1) hab).symm
  set Θ := FundamentalGroup.map τ (a 1)
  set Ψ := mapOfEq σ hx
  have hΨ : Injective Ψ := by
    have key : ∀ (x : M) (h : σ (b 1) = x), Injective (mapOfEq σ h) := fun x h => by
      subst h
      intro u v huv
      rw [mapOfEq_rfl, mapOfEq_rfl] at huv
      exact hσ _ huv
    exact key _ hx
  have hγ : Ψ (circleClass b) = Θ (circleClass a) := by
    show mapOfEq σ hx _ = FundamentalGroup.map τ (a 1) _
    rw [← mapOfEq_rfl τ, ← map_positiveGenerator_one b, ← map_positiveGenerator_one a,
      ← mapOfEq_rfl a, ← mapOfEq_rfl b, mapOfEq_mapOfEq, mapOfEq_mapOfEq]
    exact mapOfEq_congr hab.symm _ _ _
  rw [circleClass_eq_torusClass, circleClass_eq_torusClass] at hγ
  generalize hk : Circle.degree (ContinuousMap.fst.comp a) = k at hγ ⊢
  generalize hl : Circle.degree (ContinuousMap.snd.comp a) = l at hγ
  generalize hk' : Circle.degree (ContinuousMap.fst.comp b) = k' at hγ ⊢
  generalize hl' : Circle.degree (ContinuousMap.snd.comp b) = l' at hγ
  have hdx := hd hx
  have inj0 : ∀ (p : Circle × Circle) {x y x' y' : ℤ},
      torusClass p x y = torusClass p x' y' → x = x' := fun p _ _ _ _ e => by
    have := congrArg (fun z => (torusEquiv p.1 p.2 z).1) e
    simpa [torusEquiv_torusClass] using this
  have h01 : ∀ (p : Circle × Circle) (j : ℤ), torusClass p 0 j = torusClass p 0 1 ^ j :=
    fun p j => by simp [torusClass_zpow]
  -- the winding along the first circles vanishes in one torus when it does in the other
  have hkk : k' = 0 → k = 0 := fun h0 => by
    subst h0
    rw [h01, map_zpow] at hγ
    rcases hdx with e | e <;> rw [e] at hγ
    · rw [← map_zpow, torusClass_zpow, mul_zero] at hγ
      exact inj0 _ (hτ _ hγ.symm)
    · rw [← map_inv, ← map_zpow, inv_zpow', torusClass_zpow, mul_zero] at hγ
      exact inj0 _ (hτ _ hγ.symm)
  by_contra hne
  have hk0 : k ≠ 0 := fun h0 => hne ⟨h0, by
    subst h0
    rw [h01 (a 1), map_zpow] at hγ
    rcases hdx with e | e
    · rw [← e, ← map_zpow, torusClass_zpow, mul_zero] at hγ
      exact inj0 _ (hΨ hγ)
    · rw [← inv_eq_iff_eq_inv.2 e, ← map_inv, ← map_zpow, inv_zpow', torusClass_zpow,
        mul_zero] at hγ
      exact inj0 _ (hΨ hγ)⟩
  have hk0' : k' ≠ 0 := fun h0 => hk0 (hkk h0)
  set H := Subgroup.closure {Θ (torusClass (a 1) k l), Θ (torusClass (a 1) 0 1)}
  have hH : H = (Subgroup.closure {torusClass (a 1) k l, torusClass (a 1) 0 1}).map Θ := by
    rw [MonoidHom.map_closure, image_pair]
  have hH' : H = (Subgroup.closure {torusClass (b 1) k' l', torusClass (b 1) 0 1}).map Ψ := by
    rw [MonoidHom.map_closure, image_pair, hγ]
    rcases hdx with e | e
    · rw [show Ψ (torusClass (b 1) 0 1) = _ from e]
    · rw [show Ψ (torusClass (b 1) 0 1) = _ from e]
      refine le_antisymm ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2 ?_)
      · rintro _ (rfl | rfl)
        · exact Subgroup.subset_closure (by simp)
        · exact (Subgroup.inv_mem_iff _).1 (Subgroup.subset_closure (by simp))
      · rintro _ (rfl | rfl)
        · exact Subgroup.subset_closure (by simp)
        · exact Subgroup.inv_mem _ (Subgroup.subset_closure (by simp))
  have hfin : H.relIndex Θ.range ≠ 0 := by
    rw [hH, MonoidHom.range_eq_map, Subgroup.relIndex_map_map_of_injective _ _ (hτ _),
      Subgroup.relIndex_top_right]
    exact index_closure_torusClass_ne_zero _ hk0
  have hfin' : H.relIndex Ψ.range ≠ 0 := by
    rw [hH', MonoidHom.range_eq_map, Subgroup.relIndex_map_map_of_injective _ _ hΨ,
      Subgroup.relIndex_top_right]
    exact index_closure_torusClass_ne_zero _ hk0'
  refine hn (areCommensurable_of_mapOfEq hx ⟨fun h0 => hfin' ?_, fun h0 => hfin ?_⟩)
  · exact Subgroup.relIndex_eq_zero_of_le_left (hH ▸ Subgroup.map_le_range _ _) h0
  · exact Subgroup.relIndex_eq_zero_of_le_left (hH' ▸ Subgroup.map_le_range _ _) h0

end Manifold3.SeifertIsotopy

end
