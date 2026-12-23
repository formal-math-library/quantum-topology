/-
The total chains of a capping system with excision compute the chains of the base group.
-/
import Canon.Lemmas.StableMappingClass.Closing.Augment

/-!
# The total chains of a capping system compute the homology of the base group

With excision, `augment (modCx μ)` is a quasi-isomorphism for every `Q`-module `M`
(`augment_qis`).  The module is a quotient of `Q →₀ M`, which sits in the induced chains of `G 0`
over `Q`, where the augmentation is already known to be a quasi-isomorphism; a cycle of the cone
lifts to `Q →₀ M` up to a cycle of one degree less in the kernel of the summation, so induction
on the degree, over all modules at once, finishes the proof.
-/

noncomputable section

namespace StableMappingClass.Closing

open Finsupp

/-- A map of chains degree by degree. -/
theorem chains_apply {G H : Type} [Group G] [Group H] {f : G →* H} {A : GCx G} {B : GCx H}
    (F : GHom f A B) (x : Chains A) (j : ℕ) :
    F.chains.f x j = chainMapDeg f F.hom.f j (x j) :=
  DirectSum.map_apply _ _ _

/-- A map of coefficients applied to chains coefficient by coefficient. -/
def chainsRaw {G : Type} [Group G] {A B : GCx G} (F : A.X.carrier →+ B.X.carrier) :
    (Chains A).carrier →+ (Chains B).carrier :=
  DirectSum.map fun _ => Finsupp.mapRange.addMonoidHom F

/-- The coefficients of the image. -/
theorem chainsRaw_apply {G : Type} [Group G] {A B : GCx G} (F : A.X.carrier →+ B.X.carrier)
    (x : Chains A) (j : ℕ) :
    chainsRaw F x j = Finsupp.mapRange.addMonoidHom F (x j) :=
  DirectSum.map_apply _ _ _

/-- Chains along the identity are coefficientwise. -/
theorem chains_eq_raw {G : Type} [Group G] {A B : GCx G} (F : GHom (MonoidHom.id G) A B)
    (x : Chains A) : F.chains.f x = chainsRaw F.hom.f x :=
  DFinsupp.ext fun j =>
    ((chains_apply F x j).trans (chainMapDeg_id _ _ _)).trans (chainsRaw_apply _ _ _).symm

/-- The regular action twisted by a module. -/
def leftAction {Q : Type} [Group Q] {M : Type} [AddCommGroup M] (μ : Q →* AddMonoid.End M) :
    Q →* AddMonoid.End (Q →₀ M) where
  toFun g := indMap (fun γ => g * γ) (μ g)
  map_one' := AddMonoidHom.ext fun v => by
    change indMap (fun γ => 1 * γ) (μ 1) v = v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single γ m => simp
  map_mul' g h := AddMonoidHom.ext fun v => by
    change indMap (fun γ => g * h * γ) (μ (g * h)) v =
      indMap (fun γ => g * γ) (μ g) (indMap (fun γ => h * γ) (μ h) v)
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single γ m => simp [mul_assoc]

/-- The sum of the values. -/
def sumValues (Q M : Type) [AddCommGroup M] : (Q →₀ M) →+ M :=
  Finsupp.liftAddHom fun _ => AddMonoidHom.id M

/-- The sum of one value. -/
@[simp]
theorem sumValues_single {Q M : Type} [AddCommGroup M] (γ : Q) (m : M) :
    sumValues Q M (single γ m) = m :=
  Finsupp.liftAddHom_apply_single _ _ _

namespace CappingSystem

variable {Q : Type} [Group Q] (S : CappingSystem Q)

/-- An equivariant map as a map of constant systems. -/
@[reducible]
def constMap {B B' : GCx Q} (F : GHom (MonoidHom.id Q) B B') :
    CoeffSys.Hom (S.const B) (S.const B') where
  app p :=
    { hom := F.hom
      equivariant := fun g x => F.equivariant (S.π p g) x }
  natural _ _ _ := rfl

/-- The cone of the augmentation. -/
abbrev augCone (B : GCx Q) : Cx := Cx.cone (S.augment B)

/-- Elements of the cone agree when their components do. -/
theorem augCone_ext {B : GCx Q} {z z' : (S.augCone B).carrier}
    (h1 : ∀ p j, z.1 p j = z'.1 p j) (h2 : ∀ j, z.2 j = z'.2 j) : z = z' :=
  Prod.ext (DFinsupp.ext fun p => DFinsupp.ext (h1 p)) (DFinsupp.ext h2)

/-- A map of coefficients applied to total chains coefficient by coefficient. -/
def totRaw {B B' : GCx Q} (F : B.X.carrier →+ B'.X.carrier) :
    (S.const B).TotChains.carrier →+ (S.const B').TotChains.carrier :=
  DirectSum.map fun p => chainsRaw (A := GCx.res (S.π p) B) (B := GCx.res (S.π p) B') F

/-- The coefficients of the image on one level. -/
theorem totRaw_apply {B B' : GCx Q} (F : B.X.carrier →+ B'.X.carrier)
    (x : (S.const B).TotChains) (p : ℕ) :
    S.totRaw F x p = chainsRaw (A := GCx.res (S.π p) B) (B := GCx.res (S.π p) B') F (x p) :=
  DirectSum.map_apply _ _ _

/-- A map of coefficients applied to the cone coefficient by coefficient. -/
def coneRaw {B B' : GCx Q} (F : B.X.carrier →+ B'.X.carrier) :
    (S.augCone B).carrier →+ (S.augCone B').carrier :=
  AddMonoidHom.prodMap (S.totRaw F) (chainsRaw F)

/-- The coefficients of the image in the total chains. -/
theorem coneRaw_fst {B B' : GCx Q} (F : B.X.carrier →+ B'.X.carrier) (z : S.augCone B)
    (p j : ℕ) :
    (S.coneRaw F z).1 p j = Finsupp.mapRange.addMonoidHom F (z.1 p j) := by
  change S.totRaw F z.1 p j = _
  rw [totRaw_apply]
  exact chainsRaw_apply _ _ _

/-- The coefficients of the image in the chains of `Q`. -/
theorem coneRaw_snd {B B' : GCx Q} (F : B.X.carrier →+ B'.X.carrier) (z : S.augCone B) (j : ℕ) :
    (S.coneRaw F z).2 j = Finsupp.mapRange.addMonoidHom F (z.2 j) :=
  chainsRaw_apply _ _ _

/-- The augmentation is natural. -/
theorem augment_natural {B B' : GCx Q} (F : GHom (MonoidHom.id Q) B B')
    (x : (S.const B).TotChains) :
    (S.augment B').f ((S.constMap F).totChains.f x) = F.chains.f ((S.augment B).f x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | of p v =>
    change (S.augment B').f ((S.constMap F).ladder.tot.f ((S.const B).ladder.inc p v)) =
      F.chains.f ((S.augment B).f ((S.const B).ladder.inc p v))
    rw [Ladder.Hom.tot_inc]
    rcases p with _ | p
    · rw [augment_inc_zero, augment_inc_zero]
      change (S.constHom B' 0).chains.f (((S.constMap F).app 0).chains.f v) = _
      rw [← chains_comp, ← chains_comp]
      exact chains_congr (by ext; rfl) _ _ (fun _ => rfl) v
    · rw [augment_inc_succ, augment_inc_succ, map_zero]

/-- An equivariant map of coefficients commutes with the differential of the cone. -/
theorem coneRaw_d {B B' : GCx Q} (F : GHom (MonoidHom.id Q) B B') (z : S.augCone B) :
    S.coneRaw F.hom.f ((S.augCone B).d z) = (S.augCone B').d (S.coneRaw F.hom.f z) := by
  have h : ∀ x, S.totRaw F.hom.f x = (S.constMap F).totChains.f x := fun x =>
    DFinsupp.ext fun p => by
      rw [totRaw_apply]
      refine ((chains_eq_raw ((S.constMap F).app p) (x p)).symm).trans ?_
      exact (DirectSum.map_apply
        (fun q => (((S.constMap F).app q).chains.f :
          (Chains ((S.const B).K q)).carrier →+ (Chains ((S.const B').K q)).carrier)) p x).symm
  obtain ⟨a, b⟩ := z
  refine Prod.ext ?_ ?_
  · change S.totRaw F.hom.f (-(S.const B).TotChains.d a) =
      -(S.const B').TotChains.d (S.totRaw F.hom.f a)
    rw [map_neg, h, h, (S.constMap F).totChains.comm]
  · change chainsRaw F.hom.f ((S.augment B).f a + (Chains B).d b) =
      (S.augment B').f (S.totRaw F.hom.f a) + (Chains B').d (chainsRaw F.hom.f b)
    rw [h, augment_natural, map_add, ← chains_eq_raw F, ← chains_eq_raw F, ← chains_eq_raw F,
      F.chains.comm]

/-- All components of degree at least `n` vanish. -/
def Below {B : GCx Q} (n : ℕ) (z : S.augCone B) : Prop :=
  (∀ p j, n ≤ p + j + 1 → z.1 p j = 0) ∧ ∀ j, n ≤ j → z.2 j = 0

/-- A map of coefficients keeps the degrees. -/
theorem Below.coneRaw {B B' : GCx Q} (F : B.X.carrier →+ B'.X.carrier) {n : ℕ}
    {z : S.augCone B} (h : S.Below n z) : S.Below n (S.coneRaw F z) :=
  ⟨fun p j hj => by rw [coneRaw_fst, h.1 p j hj, map_zero],
    fun j hj => by rw [coneRaw_snd, h.2 j hj, map_zero]⟩

/-- Every element of the cone lies in bounded degrees. -/
theorem exists_below {B : GCx Q} (z : S.augCone B) : ∃ n, S.Below n z := by
  classical
  obtain ⟨a, b⟩ := z
  have hb : ∀ {G : Type} [Group G] (A : GCx G) (x : Chains A), ∃ n, ∀ j, n ≤ j → x j = 0 :=
    fun A x => ⟨(DFinsupp.support x).sup id + 1, fun j hj => by
      by_contra hne
      exact absurd (Finset.le_sup (f := id) (DFinsupp.mem_support_iff.2 hne)) (by simp; omega)⟩
  suffices ha : ∃ n, ∀ p j, n ≤ p + j → a p j = 0 by
    obtain ⟨n, hn⟩ := ha
    obtain ⟨k, hk⟩ := hb _ b
    exact ⟨n + k + 1, fun p j h => hn p j (by omega), fun j h => hk j (by omega)⟩
  induction a using DirectSum.induction_on with
  | zero => exact ⟨0, fun _ _ _ => rfl⟩
  | add x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨k, hk⟩ := hy
    refine ⟨n + k, fun p j h => ?_⟩
    rw [DirectSum.add_apply, DirectSum.add_apply, hn p j (by omega), hk p j (by omega), add_zero]
  | of q v =>
    obtain ⟨n, hn⟩ := hb _ v
    refine ⟨q + n, fun p j h => ?_⟩
    rcases eq_or_ne p q with rfl | hne
    · rw [DirectSum.of_eq_same]; exact hn j (by omega)
    · rw [DirectSum.of_eq_of_ne _ _ _ hne]; rfl

variable {M : Type} [AddCommGroup M] (μ : Q →* AddMonoid.End M)

/-- The differential of the cone of a module lowers the degree. -/
theorem Below.d {n : ℕ} {z : S.augCone (modCx μ)} (h : S.Below (n + 1) z) :
    S.Below n ((S.augCone (modCx μ)).d z) := by
  obtain ⟨a, b⟩ := z
  refine ⟨fun p j hj => ?_, fun j hj => ?_⟩
  · change (-(S.const (modCx μ)).ladder.totD a) p j = 0
    have h1 : ((S.const (modCx μ)).ladder.V p).d (a p) j = 0 := by
      change (chainsLadder _).totD (a p) j = 0
      rw [Ladder.totD_apply, h.1 p (j + 1) (by omega), map_zero, add_zero,
        show ((chainsLadder ((S.const (modCx μ)).K p)).V j).d (a p j) = 0 from
          Finsupp.ext fun _ => rfl, smul_zero]
    have h2 : ((S.const (modCx μ)).bdryFaces p).f (a (p + 1)) j = 0 := by
      rw [CoeffSys.bdryFaces_apply, DFinsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [DirectSum.smul_apply, chains_apply, h.1 (p + 1) j (by omega), map_zero, smul_zero]
    rw [DFinsupp.neg_apply, DFinsupp.neg_apply, Ladder.totD_apply, DirectSum.add_apply,
      DirectSum.smul_apply, h1, h2, smul_zero, add_zero, neg_zero]
  · change ((S.augment (modCx μ)).f a + (chainsLadder (modCx μ)).totD b) j = 0
    rw [DirectSum.add_apply, augment, Ladder.aug_apply, chains_apply, h.1 0 j (by omega),
      map_zero, zero_add, Ladder.totD_apply, h.2 (j + 1) (by omega), map_zero, add_zero,
      show ((chainsLadder (modCx μ)).V j).d (b j) = 0 from Finsupp.ext fun _ => rfl, smul_zero]

/-- Degree zero of the induced chains of `G 0` over `Q`. -/
@[reducible]
def intoClosed : GHom (MonoidHom.id Q) (modCx (leftAction μ)) (S.closedFibre μ) where
  hom :=
    { f := ((chainsLadder (modCx (indAction (M := M) (S.π 0)))).inc 0).comp
        (Finsupp.singleAddHom default)
      comm := fun v => by
        change (chainsLadder (modCx (indAction (M := M) (S.π 0)))).inc 0 (single default 0) =
          (chainsLadder (modCx (indAction (M := M) (S.π 0)))).tot.d
            ((chainsLadder (modCx (indAction (M := M) (S.π 0)))).inc 0 (single default v))
        rw [Ladder.tot_d_inc_zero, modCx_chains_d, single_zero] }
  equivariant g v := by
    change (chainsLadder (modCx (indAction (M := M) (S.π 0)))).inc 0
        (single default (leftAction μ g v)) = (translate (S.π 0) μ g).chains.f _
    erw [chains_gen]
    rw [Subsingleton.elim (⇑(MonoidHom.id (S.G 0)) ∘ (default : Fin 0 → S.G 0)) default]
    rfl

/-- The sum of the values in degree zero of the induced chains of `G 0` over `Q`. -/
def closedSum : Cx.Hom (S.closedFibre μ).X (Cx.ofGroup M) :=
  (chainsLadder (modCx (indAction (M := M) (S.π 0)))).aug
    { f := Finsupp.liftAddHom fun _ => sumValues Q M
      comm := fun v => by
        rw [modCx_chains_d, map_zero]
        rfl }
    fun x => by
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
        simp only [map_add] at ha hb ⊢
        rw [ha, hb, add_zero]
      | single g v =>
        change Finsupp.liftAddHom (fun _ : Fin 0 → S.G 0 => sumValues Q M)
          (bdry (modCx (indAction (M := M) (S.π 0))) 0 (single g v)) = 0
        rw [bdry_single, map_add, map_sum, Finsupp.liftAddHom_apply_single, Fin.sum_univ_one,
          map_zsmul, Finsupp.liftAddHom_apply_single]
        have hv : ∀ e, sumValues Q M (indAction (S.π 0) e v) = sumValues Q M v := fun e => by
          induction v using Finsupp.induction_linear with
          | zero => simp
          | add a b ha hb => simp only [map_add, ha, hb]
          | single γ m => simp
        rw [hv]
        simp

/-- The sum of the values on a generator. -/
theorem closedSum_indGen (b : ℕ) (x : Fin b → S.G 0) (γ : Q) (m : M) :
    (S.closedSum μ).f (indGen (S.π 0) μ b x γ m) = if b = 0 then m else 0 := by
  simp only [closedSum, indGen, AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply]
  rcases b with _ | b
  · rw [Ladder.aug_inc_zero, if_pos rfl]
    simp
  · rw [Ladder.aug_inc_succ, if_neg b.succ_ne_zero]

/-- The sum of the values as a map from the induced chains to the module. -/
@[reducible]
def fromClosed : GHom (MonoidHom.id Q) (S.closedFibre μ) (modCx μ) where
  hom := S.closedSum μ
  equivariant g v := by
    refine induced_ext (S.π 0) μ ((S.closedSum μ).f.comp ((S.closedFibre μ).ρ g))
      (((μ g : M →+ M)).comp ((S.closedSum μ).f : (S.closedFibre μ).X.carrier →+ M))
      (fun b x γ m => ?_) v
    change (S.closedSum μ).f ((induced (S.π 0) μ).ρ g (indGen (S.π 0) μ b x γ m)) =
      μ g ((S.closedSum μ).f (indGen (S.π 0) μ b x γ m))
    rw [translate_indGen, closedSum_indGen, closedSum_indGen]
    split_ifs
    · rfl
    · exact (map_zero (μ g)).symm

/-- Into the induced chains and out again is the sum of the values. -/
theorem fromClosed_intoClosed (v : Q →₀ M) :
    (S.fromClosed μ).hom.f ((S.intoClosed μ).hom.f v) = sumValues Q M v := by
  change (S.closedSum μ).f
    ((chainsLadder (modCx (indAction (M := M) (S.π 0)))).inc 0 (single default v)) = _
  rw [closedSum, Ladder.aug_inc_zero]
  exact Finsupp.liftAddHom_apply_single _ _ _

/-- The sum of the values as an equivariant map. -/
@[reducible]
def sumHom : GHom (MonoidHom.id Q) (modCx (leftAction μ)) (modCx μ) :=
  modHom _ _ (sumValues Q M) fun g v => by
    change sumValues Q M (indMap (fun γ => g * γ) (μ g) v) = μ g (sumValues Q M v)
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single γ m => simp

/-- The regular action on the kernel of the sum of the values. -/
def kerAction : Q →* AddMonoid.End (sumValues Q M).ker where
  toFun g := ((leftAction μ g : (Q →₀ M) →+ (Q →₀ M)).comp
    (sumValues Q M).ker.subtype).codRestrict _ fun v =>
      ((sumHom μ).equivariant g v.1).trans (by
        change μ g (sumValues Q M v.1) = 0
        rw [show sumValues Q M v.1 = 0 from v.2, map_zero])
  map_one' := AddMonoidHom.ext fun v => Subtype.ext (end_apply_one (leftAction μ) v.1)
  map_mul' g h := AddMonoidHom.ext fun v =>
    Subtype.ext (end_apply_mul (leftAction μ) g h v.1).symm

/-- The kernel of the sum of the values included. -/
@[reducible]
def kerHom : GHom (MonoidHom.id Q) (modCx (kerAction μ)) (modCx (leftAction μ)) :=
  modHom _ _ (sumValues Q M).ker.subtype fun _ _ => rfl

/-- A value at one. -/
abbrev atOne : M →+ (Q →₀ M) := Finsupp.singleAddHom 1

/-- The projection onto the kernel of the sum of the values. -/
def kerProj : (Q →₀ M) →+ (sumValues Q M).ker :=
  (AddMonoidHom.id _ - atOne.comp (sumValues Q M)).codRestrict _ fun v => by
    change sumValues Q M (v - single 1 (sumValues Q M v)) = 0
    rw [map_sub, sumValues_single, sub_self]

/-- The projection and the value at one split the regular module. -/
theorem kerProj_add (v : Q →₀ M) :
    (kerProj v : Q →₀ M) + single 1 (sumValues Q M v) = v := by
  change v - single 1 (sumValues Q M v) + single 1 (sumValues Q M v) = v
  rw [sub_add_cancel]

/-- **With excision, the total chains of a capping system compute the chains of the base group
in every module.** -/
theorem augment_qis (hS : S.Excision) {M : Type} [AddCommGroup M] (μ : Q →* AddMonoid.End M) :
    Cx.Qis (S.augment (modCx μ)) := by
  suffices H : ∀ (n : ℕ) (M : Type) [AddCommGroup M] (μ : Q →* AddMonoid.End M)
      (z : S.augCone (modCx μ)), S.Below n z → (S.augCone (modCx μ)).d z = 0 →
        ∃ w, (S.augCone (modCx μ)).d w = z by
    intro z hz
    obtain ⟨n, hn⟩ := S.exists_below z
    exact H n M μ z hn hz
  intro n
  induction n with
  | zero =>
    intro M _ μ z h _
    exact ⟨0, (map_zero _).trans (S.augCone_ext (fun p j => (h.1 p j (Nat.zero_le _)).symm)
      fun j => (h.2 j (Nat.zero_le _)).symm)⟩
  | succ n ih =>
    intro M _ μ z h hz
    let lift : S.augCone (modCx (leftAction μ)) :=
      S.coneRaw (B := modCx μ) (B' := modCx (leftAction μ)) atOne z
    let y : S.augCone (modCx (kerAction μ)) :=
      S.coneRaw (B := modCx (leftAction μ)) (B' := modCx (kerAction μ)) kerProj
        ((S.augCone _).d lift)
    have hlift : S.coneRaw (sumHom μ).hom.f lift = z := S.augCone_ext
      (fun p j => by
        rw [coneRaw_fst, coneRaw_fst]
        exact Finsupp.ext fun g => sumValues_single _ _)
      (fun j => by
        rw [coneRaw_snd, coneRaw_snd]
        exact Finsupp.ext fun g => sumValues_single _ _)
    have hqd : S.coneRaw (sumHom μ).hom.f ((S.augCone _).d lift) = 0 := by
      rw [coneRaw_d, hlift, hz]
    have hy : S.coneRaw (kerHom μ).hom.f y = (S.augCone _).d lift := S.augCone_ext
      (fun p j => by
        have h0 := congrArg (fun w => w.1 p j) hqd
        rw [coneRaw_fst] at h0
        rw [coneRaw_fst, coneRaw_fst]
        refine Finsupp.ext fun g => ?_
        have h1 : sumValues Q M ((((S.augCone _).d lift).1 p j) g) = 0 := DFunLike.congr_fun h0 g
        have h2 := kerProj_add ((((S.augCone _).d lift).1 p j) g)
        rwa [h1, single_zero, add_zero] at h2)
      (fun j => by
        have h0 := congrArg (fun w => w.2 j) hqd
        rw [coneRaw_snd] at h0
        rw [coneRaw_snd, coneRaw_snd]
        refine Finsupp.ext fun g => ?_
        have h1 : sumValues Q M ((((S.augCone _).d lift).2 j) g) = 0 := DFunLike.congr_fun h0 g
        have h2 := kerProj_add ((((S.augCone _).d lift).2 j) g)
        rwa [h1, single_zero, add_zero] at h2)
    have hcycle : (S.augCone (modCx (kerAction μ))).d y = 0 := by
      have h0 : S.coneRaw (kerHom μ).hom.f ((S.augCone _).d y) = 0 := by
        rw [coneRaw_d, hy, Cx.d_d]
      refine S.augCone_ext (fun p j => ?_) fun j => ?_
      · have h1 := congrArg (fun w => w.1 p j) h0
        rw [coneRaw_fst] at h1
        exact Finsupp.ext fun g => Subtype.ext (DFunLike.congr_fun h1 g)
      · have h1 := congrArg (fun w => w.2 j) h0
        rw [coneRaw_snd] at h1
        exact Finsupp.ext fun g => Subtype.ext (DFunLike.congr_fun h1 g)
    obtain ⟨w, hw⟩ := ih _ (kerAction μ) y
      ((Below.d S _ (h.coneRaw S _)).coneRaw S _) hcycle
    obtain ⟨u, hu⟩ := S.augment_closedFibre_qis μ hS
      (S.coneRaw (S.intoClosed μ).hom.f (lift - S.coneRaw (kerHom μ).hom.f w)) (by
        change (S.augCone _).d _ = 0
        rw [← coneRaw_d, map_sub, ← coneRaw_d, hw, hy, sub_self, map_zero])
    refine ⟨S.coneRaw (S.fromClosed μ).hom.f u, ?_⟩
    rw [← coneRaw_d, show (S.augCone (S.closedFibre μ)).d u = _ from hu]
    have hcomp : ∀ v, S.coneRaw (S.fromClosed μ).hom.f (S.coneRaw (S.intoClosed μ).hom.f v) =
        S.coneRaw (sumHom μ).hom.f v := fun v => S.augCone_ext
      (fun p j => by
        rw [coneRaw_fst, coneRaw_fst, coneRaw_fst]
        exact Finsupp.ext fun g => S.fromClosed_intoClosed μ _)
      (fun j => by
        rw [coneRaw_snd, coneRaw_snd, coneRaw_snd]
        exact Finsupp.ext fun g => S.fromClosed_intoClosed μ _)
    have hker : S.coneRaw (sumHom μ).hom.f (S.coneRaw (kerHom μ).hom.f w) = 0 := S.augCone_ext
      (fun p j => by
        rw [coneRaw_fst, coneRaw_fst]
        exact Finsupp.ext fun g => ((w.1 p j) g).2)
      (fun j => by
        rw [coneRaw_snd, coneRaw_snd]
        exact Finsupp.ext fun g => ((w.2 j) g).2)
    rw [hcomp, map_sub, hlift, hker, sub_zero]

end CappingSystem

end StableMappingClass.Closing
