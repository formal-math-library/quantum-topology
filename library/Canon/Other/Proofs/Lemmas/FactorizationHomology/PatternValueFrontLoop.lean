import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternCrossing
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternFramingPaths
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternFrontLoop
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternValuePaths
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Pattern.FullyFaithful

/-!
# Values of the generating paths of families of points

The value functor takes a canonical path to the identity, the crossing of a band by one point to
its jump, the half turn of neighbours to the braiding of their exchange and one turn of a framing
to the twist.

## Main results

* `Canon.GluingPattern.patternValue_map_canonicalPath`
* `Canon.GluingPattern.patternValue_map_crossingPath`
* `Canon.GluingPattern.patternValue_map_frontLoop`, `Canon.GluingPattern.frontLoop_freeJumpLoop`
-/

open CategoryTheory MonoidalCategory Complex Set Topology Function
open scoped unitInterval

noncomputable section

namespace Canon

/-- A functor on a fundamental groupoid at a composite path. -/
theorem map_mk_trans {X : Type*} [TopologicalSpace X] {C : Type*} [Category C]
    (F : FundamentalGroupoid X ⥤ C) {x y z : X} (p : Path x y) (q : Path y z) :
    F.map (X := ⟨x⟩) (Y := ⟨z⟩) (Path.Homotopic.Quotient.mk (p.trans q)) =
      F.map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk p) ≫
        F.map (X := ⟨y⟩) (Y := ⟨z⟩) (Path.Homotopic.Quotient.mk q) := by
  rw [show Path.Homotopic.Quotient.mk (p.trans q) = CategoryStruct.comp
    (obj := FundamentalGroupoid X) (X := ⟨x⟩) (Y := ⟨y⟩) (Z := ⟨z⟩)
    (Path.Homotopic.Quotient.mk p) (Path.Homotopic.Quotient.mk q) from
      (Path.Homotopic.Quotient.mk_trans p q).trans rfl]
  exact F.map_comp _ _

/-- A functor on a fundamental groupoid at the path backwards of one which it makes trivial. -/
theorem map_mk_symm {X : Type*} [TopologicalSpace X] {C : Type*} [Category C]
    (F : FundamentalGroupoid X ⥤ C) {x y : X} (p : Path x y) (e : F.obj ⟨x⟩ = F.obj ⟨y⟩)
    (h : F.map (X := ⟨x⟩) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk p) = eqToHom e) :
    F.map (X := ⟨y⟩) (Y := ⟨x⟩) (Path.Homotopic.Quotient.mk p.symm) = eqToHom e.symm := by
  rw [show Path.Homotopic.Quotient.mk p.symm = Groupoid.inv
    (X := (⟨x⟩ : FundamentalGroupoid X)) (Y := ⟨y⟩) (Path.Homotopic.Quotient.mk p) from rfl,
    Groupoid.inv_eq_inv, F.map_inv]
  exact IsIso.inv_eq_of_hom_inv_id (by rw [h]; simp)

namespace ListedMove

universe v u t

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] {a : Mon A}
  {r : ℕ} {K : Type t} [LinearOrder K]

/-- A rearrangement into an equal list. -/
theorem listMap_comp_eqToHom {N L M : List (Fin r)} (e : value a L = value a M) (h : L = M)
    (p : N.Perm L) (q : N.Perm M) : (listMap a p).hom ≫ eqToHom e = (listMap a q).hom := by
  subst h
  simp

/-- A jump to keys with the same list. -/
theorem step_comp_eqToHom (Φ : freeModule a ≅ freeModule a) (k : Fin r → K) {k' k'' : Fin r → K}
    (h : keyList k' = keyList k'') (j : Fin r) (e : keyValue a k' = keyValue a k'') :
    (step Φ k k' j).hom ≫ eqToHom e = (step Φ k k'' j).hom := by
  simp only [step, unfront, Iso.trans_hom, Category.assoc]
  rw [listMap_comp_eqToHom e h]

/-- A jump of the index which is first at both ends is that of a head. -/
theorem step_eq_jumpHead (Φ : freeModule a ≅ freeModule a) {k k' : Fin r → K} {j : Fin r}
    {L : List (Fin r)} (h : keyList k = j :: L) (h' : keyList k' = j :: L)
    (e : keyValue a k = value a (j :: L)) (e' : value a (j :: L) = keyValue a k') :
    (step Φ k k' j).hom = eqToHom e ≫ (jumpHead Φ j L).hom ≫ eqToHom e' := by
  have hn : (j :: L).Nodup := h ▸ nodup_keyList k
  obtain rfl : L = restList k j := by
    rw [restList, h, List.filter_cons_of_neg (by simp), List.filter_eq_self.2 fun x hx => ?_]
    exact decide_eq_true fun e => (List.nodup_cons.1 hn).1 (e ▸ hx)
  have key : ∀ {L M : List (Fin r)} (p : L.Perm M) (g : L = M) (e : value a L = value a M),
      L.Nodup → listMap a p = eqToIso e := by
    rintro L M p rfl e hL
    exact listMap_refl hL
  simp only [step, unfront, Iso.trans_hom, Iso.symm_hom]
  rw [key _ h.symm e.symm hn, key _ h'.symm e' hn]
  simp

end ListedMove

namespace GluingPattern

open ListedMove

universe v u

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A]
  [BalancedBraided A] {a : Mon A} {n r : ℕ} {P : GluingPattern n}
  {J : Fin n → (freeModule a ≅ freeModule a)} (hJ : P.JumpsExchange J)

include hJ

/-- The canonical path of a family goes to the identity. -/
theorem patternValue_map_canonicalPath (c : P.PointFamily r) :
    (patternValue J hJ r).map (X := ⟨c⟩) (Y := ⟨P.standardFamily (P.order c)⟩)
        (Path.Homotopic.Quotient.mk (P.canonicalPath c)) =
      eqToHom (patternValue_obj_eq hJ (P.order_standardFamily (P.order c)).symm) := by
  let q := P.straightPath (P.raise c 1) (P.standardFamily (P.order c)) (P.inHalfPlane_raise c)
    (P.inHalfPlane_standardFamily _) (by simp)
  have h₁ := patternValue_map_of_continuous hJ (P.raisePath c)
    ⟨fun i => continuousOn_univ.2 (by
        show Continuous fun s => P.position ((P.raise c s).point i)
        simp only [position_raise]
        fun_prop),
      fun i => (continuousOn_const (c := arg (c.framing i))).congr fun _ _ => rfl⟩
    (fun t => P.order_raise c t) (P.order_raise c 1).symm
  have hpos : ∀ t i, P.position ((q t).point i) = lineMapPoint (P.position ((P.raise c 1).point i))
      (P.position ((P.standardFamily (P.order c)).point i)) t := fun t i =>
    P.position_unfold_of_im_pos
      (im_lineMapPoint_pos (P.inHalfPlane_raise c i) (P.inHalfPlane_standardFamily _ i) t)
  have hord : P.order (P.standardFamily (P.order c)) = P.order (P.raise c 1) := by simp
  have h₂ := patternValue_map_of_continuous hJ q
    ⟨fun i => continuousOn_univ.2 (by
        simp only [hpos, lineMapPoint]
        fun_prop),
      fun i => continuousOn_univ.2 (by
        have e : ∀ t, arg ((q t).framing i) = (lineMapPoint (log ((P.raise c 1).framing i))
            (log ((P.standardFamily (P.order c)).framing i)) t).im := fun t => by
          rw [← log_im]
          exact congrArg Complex.im (log_framing_straight (P.inHalfPlane_raise c)
            (P.inHalfPlane_standardFamily _) (injective_lineMapPoint (by simp)) t i)
        simp only [e, lineMapPoint]
        fun_prop)⟩
    (fun t => P.order_eq_order fun i j h => by
      simp only [key, hpos]
      refine lexKey_lineMapPoint_lt h ?_ t
      have hs := P.strictMono_key_order (P.standardFamily (P.order c))
      rw [hord] at hs
      obtain ⟨k, rfl⟩ := (P.order (P.raise c 1)).surjective i
      obtain ⟨l, rfl⟩ := (P.order (P.raise c 1)).surjective j
      exact hs ((P.strictMono_key_order (P.raise c 1)).lt_iff_lt.1 h)) hord.symm
  have e : (patternValue J hJ r).map (X := ⟨c⟩) (Y := ⟨P.standardFamily (P.order c)⟩)
      (Path.Homotopic.Quotient.mk (P.canonicalPath c)) = _ ≫ _ :=
    ((patternValue J hJ r).map_comp (X := ⟨c⟩) (Y := ⟨P.raise c 1⟩)
      (Z := ⟨P.standardFamily (P.order c)⟩) (Path.Homotopic.Quotient.mk (P.raisePath c))
      (Path.Homotopic.Quotient.mk q))
  rw [e, h₁, h₂]
  erw [eqToHom_trans]

/-- The crossing of a band by one point goes to its jump. -/
theorem patternValue_map_crossingPath (b : Fin n) {j : Fin r} {w : Fin r → ℂ}
    (hw : IsBystander j w) :
    (patternValue J hJ r).map (X := ⟨P.crossingFamily b hw 0⟩) (Y := ⟨P.crossingFamily b hw 1⟩)
        (Path.Homotopic.Quotient.mk (P.crossingPath b hw)) =
      (step (J b) (P.key (P.crossingFamily b hw 0)) (P.key (P.crossingFamily b hw 1)) j).hom := by
  let c := P.crossingFamily b hw
  have hupper : ∀ s : I, 0 < s →
      P.position ((c s).point j) = P.upperEnd b (bandMiddle s : ℂ) := fun s hs => by
    rw [point_crossingFamily_self, position_bandMap, P.bandPosition_of_pos]
    simp [bandMiddle]
    exact hs
  have hlow : P.position ((c 0).point j) = P.lowerEnd b (bandMiddle 0 : ℂ) := by
    rw [point_crossingFamily_self, position_bandMap, P.bandPosition_of_nonpos]
    simp [bandMiddle]
  have hne : ∀ s {i}, i ≠ j → P.position ((c s).point i) = w i := fun s i hi =>
    P.position_crossingFamily_of_ne b hw s hi
  -- the order after the jump
  have him : ∀ s : I, (P.upperEnd b (bandMiddle s : ℂ)).im < 0 := fun s => by
    have := s.2.2
    simp [upperEnd, bandMiddle]
    linarith
  have hre : ∀ s : I,
      (P.upperEnd b (bandMiddle s : ℂ)).re = (P.upperEnd b (bandMiddle 0 : ℂ)).re := fun s => by
    simp [upperEnd, bandMiddle]
  let k : I → Fin r → ℝ ×ₗ ℝ := fun s i =>
    lexKey (if i = j then P.upperEnd b (bandMiddle s : ℂ) else w i)
  have hk : ∀ s : I, Injective (k s) := fun s i l h => by
    have h' := lexKey_injective h
    split_ifs at h' with hi hl hl
    · exact hi.trans hl.symm
    · exact absurd (h' ▸ hw.2 l hl) (him s).not_gt
    · exact absurd (h' ▸ hw.2 i hi) (him s).not_gt
    · exact hw.1 hi hl h'
  have hkl : ∀ s s' i l, k s i < k s l → k s' i < k s' l := fun s s' i l h => by
    simp only [k, lexKey_lt_lexKey] at h ⊢
    split_ifs at h ⊢ with hi hl hl
    · rcases h with h | ⟨-, h⟩ <;> exact absurd h (lt_irrefl _)
    · rw [hre s] at h
      rw [hre s']
      exact h.imp_right fun ⟨e, _⟩ => ⟨e, (him s').trans (hw.2 l hl)⟩
    · rw [hre s] at h
      rw [hre s']
      exact h.imp_right fun ⟨e, h⟩ => absurd (h.trans (him s)) (hw.2 i hi).not_gt
    · exact h
  have hkc : ∀ s : I, 0 < s → P.key (c s) = k s := fun s hs => funext fun i => by
    rcases eq_or_ne i j with rfl | hi
    · simp [key, k, hupper s hs]
    · simp [key, k, hne s hi, hi]
  have hord : ∀ s : I, 0 < s → P.order (c s) = P.order (c 1) := fun s hs =>
    P.order_eq_order fun i l h => by
      rw [hkc s hs]
      rw [hkc 1 zero_lt_one] at h
      exact hkl 1 s i l h
  have hI : ∀ s : I, s ≤ 0 → s = 0 := fun s hs => le_antisymm hs s.2.1
  obtain ⟨t, ht, hy, e⟩ := exists_patternValue_map_eq_moveValue hJ (P.crossingPath b hw)
    (t₀ := 0) zero_lt_one
    ⟨fun i => (continuousOn_singleton _ (0 : I)).mono fun s hs => hI s hs,
      fun i => (continuousOn_const (c := arg 1)).congr fun _ _ => rfl⟩
    ⟨fun i => by
      rcases eq_or_ne i j with rfl | hi
      · refine ContinuousOn.congr (Continuous.continuousOn ?_) fun s hs => hupper s hs
        exact (P.continuous_upperEnd b).comp
          (continuous_subtype_val.comp continuous_bandMiddle)
      · exact continuousOn_const.congr fun s _ => hne s hi,
      fun i => (continuousOn_const (c := arg 1)).congr fun _ _ => rfl⟩
    (fun s hs => by rw [hI s hs]; rfl) hord
  have hkt : keyList (P.key (c t)) = keyList (P.key (c 1)) := by
    rw [keyList_key, keyList_key, hord t ht]
  rw [e rfl (congrArg (value a) hkt)]
  -- the small move
  have hjumps : ∀ i, P.jumps (c 0) (c t) i = if i = j then some b else none := fun i => by
    have hq : P.radius (P.crossingFamily b hw 0) ≤ 1 / 4 := (P.isRadius_radius _).le_quarter
    have hq' : P.radius (P.crossingPath b hw 0) ≤ 1 / 4 := (P.isRadius_radius _).le_quarter
    rcases eq_or_ne i j with rfl | hi
    · rw [if_pos rfl]
      refine jumps_eq hy (o := some b) ?_ ?_
      · show (c 0).point i ∈ P.cocore b
        rw [point_crossingFamily_self]
        exact ⟨bandMiddle 0, by simp [bandMiddle], rfl⟩
      · show dist (P.position ((c t).point i)) (P.landing (c 0) i (some b)) < _
        rw [landing, hupper t ht, hlow, across, lowerEnd_lowerEnd, dist_eq_norm,
          show P.upperEnd b (bandMiddle t : ℂ) - P.upperEnd b (bandMiddle 0 : ℂ) =
            (((t : ℝ) / 2 : ℝ) : ℂ) * Complex.I by simp [upperEnd, bandMiddle]]
        have h₁ := t.2.2
        simp [abs_of_nonneg t.2.1]
        linarith
    · rw [if_neg hi]
      refine jumps_eq hy (o := none) trivial ?_
      show dist (P.position ((c t).point i)) (P.position ((c 0).point i)) < _
      rw [hne t hi, hne 0 hi, dist_self]
      linarith
  have hlist : jumpList (P.jumps (c 0) (c t)) = [(j, b)] := by
    refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup
      ((nodup_map_fst_jumpList _).of_map _) (List.nodup_singleton _)).2 fun x => ?_)
    rw [mem_jumpList, hjumps, List.mem_singleton]
    obtain ⟨i, q⟩ := x
    rcases eq_or_ne i j with rfl | hi
    · simp [eq_comm]
    · simp [hi]
  have hturn : turns (c 0) (c t) = 0 := funext fun i => turnCount_self one_ne_zero
  have hland : keysOf (P.landKey (c 0)) (update (fun _ => none) j (some b)) = k 0 :=
    funext fun i => by
      rcases eq_or_ne i j with rfl | hi
      · simp [keysOf, landKey, landing, k, hlow, across, lowerEnd_lowerEnd]
      · simp [keysOf, landKey, landing, k, hne 0 hi, hi]
  have hk1 : keyList (keysOf (P.landKey (c 0)) (update (fun _ => none) j (some b))) =
      keyList (P.key (c t)) := by
    rw [hland, hkc t ht]
    exact (keyList_eq_keyList (hk t) (hk 0) (hkl t 0))
  have hval : moveValue J (c 0) (c t) =
      step (J b) (P.key (c 0)) (P.key (c t)) j := by
    rw [moveValue, hlist, hturn, turnValue_zero]
    refine Iso.ext ((Category.id_comp _).trans ?_)
    show (step (J b) _ _ j).hom ≫ (braid a _ _).hom = _
    rw [braid_eq_eqToIso hk1, eqToIso.hom]
    exact step_comp_eqToHom _ _ hk1 _ _
  show eqToHom _ ≫ (moveValue J (c 0) (c t)).hom ≫ eqToHom _ = _
  rw [hval]
  erw [Category.id_comp]
  exact step_comp_eqToHom _ _ hkt _ _

theorem patternValue_map_cast {c c' d d' : P.PointFamily r} (p : Path c c') (h : d = c)
    (h' : d' = c') (e : (patternValue J hJ r).obj ⟨d⟩ = (patternValue J hJ r).obj ⟨c⟩)
    (e' : (patternValue J hJ r).obj ⟨c'⟩ = (patternValue J hJ r).obj ⟨d'⟩) :
    (patternValue J hJ r).map (X := ⟨d⟩) (Y := ⟨d'⟩) (Path.Homotopic.Quotient.mk (p.cast h h')) =
      eqToHom e ≫ (patternValue J hJ r).map (X := ⟨c⟩) (Y := ⟨c'⟩)
        (Path.Homotopic.Quotient.mk p) ≫ eqToHom e' := by
  subst h h'
  simp

/-- The loop of the first point of a standard family round a handle goes to the jump of a head. -/
theorem patternValue_map_frontLoop (b : Fin n) {L : List (Fin (r + 1))}
    (hL : keyList (P.key (P.standardFamily (1 : Equiv.Perm (Fin (r + 1))))) = 0 :: L) :
    (patternValue J hJ (r + 1)).map (X := ⟨P.standardFamily 1⟩) (Y := ⟨P.standardFamily 1⟩)
        (Path.Homotopic.Quotient.mk (P.frontLoop b r)) =
      eqToHom (congrArg (value a) hL) ≫ (jumpHead (J b) 0 L).hom ≫
        eqToHom (congrArg (value a) hL.symm) := by
  let c := P.crossingFamily b (isBystander_frontBystanders n r)
  let F := patternValue J hJ (r + 1)
  have hc : ∀ s, keyList (P.key (c s)) = 0 :: L := fun s => by
    rw [← hL, keyList_key, keyList_key, P.order_crossingFamily_front b s, order_standardFamily]
  have hs : ∀ s, P.order (c s) = P.order (P.standardFamily (P.order (c s))) := fun s =>
    (P.order_standardFamily _).symm
  have h₀ := map_mk_symm F (P.canonicalPath (c 0)) _ (patternValue_map_canonicalPath hJ (c 0))
  have h₁ := patternValue_map_crossingPath hJ b (isBystander_frontBystanders n r)
  rw [step_eq_jumpHead (J b) (hc 0) (hc 1) (congrArg (value a) (hc 0))
    (congrArg (value a) (hc 1).symm)] at h₁
  have h₂ := patternValue_map_canonicalPath hJ (c 1)
  rw [frontLoop, patternValue_map_cast hJ _ _ _
    (patternValue_obj_eq hJ (by simp [P.order_crossingFamily_front b]))
    (patternValue_obj_eq hJ (by simp [P.order_crossingFamily_front b]))]
  rw [map_mk_trans, map_mk_trans]
  rw [h₀, h₁, h₂]
  have key : ∀ {X X₁ X₂ Y Y₁ Y₂ Z : (Fin (r + 1) → A) ⥤ (actionMonad a A).Algebra}
      (a₁ : X = X₁) (a₂ : X₁ = X₂) (a₃ : X₂ = Z) (g : Z ⟶ Z) (b₃ : Z = Y₂) (b₂ : Y₂ = Y₁)
      (b₁ : Y₁ = Y) (u : X = Z) (u' : Z = Y),
      eqToHom a₁ ≫ ((eqToHom a₂ ≫ eqToHom a₃ ≫ g ≫ eqToHom b₃) ≫ eqToHom b₂) ≫ eqToHom b₁ =
        eqToHom u ≫ g ≫ eqToHom u' := by
    intros
    subst_vars
    simp
  exact key _ _ _ _ _ _ _ _ _

omit [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] hJ in
/-- The list of two points in the standard family. -/
theorem keyList_standardFamily_two :
    keyList (P.key (P.standardFamily (1 : Equiv.Perm (Fin 2)))) = [0, 1] := by
  rw [keyList_key, order_standardFamily]
  rfl

/-- The value at the standard family of two points: the free module on the product. -/
def standardPairIso (X : Fin 2 → A) :
    ((patternValue J hJ 2).obj ⟨P.standardFamily 1⟩).obj X ≅ (freeModule a).obj (X 0 ⊗ X 1) :=
  eqToIso (congrArg (fun L => (value a L).obj X) (keyList_standardFamily_two (P := P))) ≪≫
    (freeModule a).mapIso (whiskerLeftIso (X 0) (ρ_ (X 1)))

/-- The loop of the first of two points round a handle moves the first factor by the jump. -/
theorem frontLoop_freeJumpLoop (b : Fin n) (X : Fin 2 → A) :
    ((patternValue J hJ 2).map (X := ⟨P.standardFamily 1⟩) (Y := ⟨P.standardFamily 1⟩)
        (Path.Homotopic.Quotient.mk (P.frontLoop b 1))).app X ≫ (standardPairIso hJ X).hom =
      (standardPairIso hJ X).hom ≫
        freeJumpLoop a (fun x => freeModuleValue a ((J b).hom.app x)) (X 0) (X 1) := by
  have hF : freeJumpLoop a (fun x => freeModuleValue a ((J b).hom.app x)) (X 0) (X 1) =
      freeModuleTensorMap a ((J b).hom.app (X 0)) (X 1) := by
    conv_rhs => rw [← freeModuleExtend_value a ((J b).hom.app (X 0)), freeModuleTensorMap_extend]
    exact Monad.Algebra.Hom.ext (freeDesc_f _)
  have hn : freeModuleTensorMap a ((J b).hom.app (X 0)) (X 1 ⊗ 𝟙_ A) ≫
      (freeModule a).map (X 0 ◁ (ρ_ (X 1)).hom) =
      (freeModule a).map (X 0 ◁ (ρ_ (X 1)).hom) ≫
        freeModuleTensorMap a ((J b).hom.app (X 0)) (X 1) :=
    freeModuleTensorMap_naturality a _ _
  rw [patternValue_map_frontLoop hJ b (keyList_standardFamily_two (P := P)), hF]
  simp only [standardPairIso, NatTrans.comp_app, eqToHom_app]
  have key : ∀ {V W W' : (actionMonad a A).Algebra} (h : V = W) (h' : W = V) (h'' : V = W)
      (f : W ⟶ W) (ρ : W ≅ W') (g : W' ⟶ W'), f ≫ ρ.hom = ρ.hom ≫ g →
      (eqToHom h ≫ f ≫ eqToHom h') ≫ (eqToIso h'' ≪≫ ρ).hom =
        (eqToIso h'' ≪≫ ρ).hom ≫ g := by
    intro V W W' h h' h'' f ρ g e
    subst h
    simp [e]
  exact key _ _ _ _ ((freeModule a).mapIso (whiskerLeftIso (X 0) (ρ_ (X 1)))) _ hn

end GluingPattern

end Canon

end
