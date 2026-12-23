import Canon.Lemmas.Supergeometry.OddFrameChanges

/-!
# Sections of the twist

The sections of a power of the twist on a family of odd lines are the sections of a line bundle on
the parameters: a frame of the family gives a trivialisation, and two frames differ by a function.

## Main results

* `Supermanifold.OddFamily.TwistSection.exists_of_local`: sections can be prescribed locally.
* `Supermanifold.OddFamily.TwistSection.ext_of_frames`: a section is determined by its coefficients
  in frames over the members of an open cover.
* `Supermanifold.OddFamily.TwistSection.exists_coeff_eq_iff`: the sections on a family with a frame
  over a covering of the parameters are functions on the covering.
* `Supermanifold.OddFamily.TwistSection.bijective_coeff`: the sections on a family with a frame are
  the functions on the parameters.
* `Supermanifold.OddFamily.TwistSection.bijective_ofFunction`: the sections of an even power of the
  twist on a proper family are the functions on the parameters.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (OddIsometry)

variable {P S T T' : Supermanifold.{u}}

namespace OddFamily

variable {Y : OddFamily S} {U : Opens S.space} {k k' : ℕ} {n : ℤ}

/-- Frames over related parameters have equally many members. -/
theorem Frame.card_eq (φ : Y.Frame T k) (φ' : Y.Frame T' k') {r : Hom T' T}
    (hr : φ'.base = φ.base.comp r) (t : T'.space) : k' = k :=
  let ⟨σ, hσ, _⟩ := φ.exists_bijective φ' hr t
  Fin.equiv_iff_eq.1 ⟨.ofBijective σ hσ⟩

/-- Near each point of an open set that maps to `P` a frame is obtained by a change from a frame
over `P`. -/
theorem Frame.exists_change_incl (φ : Y.Frame P k) (φ' : Y.Frame T k) {W : Opens T.space}
    {r : Hom (T.sub W) P} (hr : φ'.base.comp (T.incl W) = φ.base.comp r) (t : W) :
    ∃ (O : Opens T.space) (j : Hom (T.sub O) (T.sub W)) (σ : Equiv.Perm (Fin k))
      (g : Fin k → OddIsometry ((T.sub O).functions ⊤)), t.1 ∈ O ∧ (T.incl W).comp j = T.incl O ∧
        IsChange φ (φ'.comp (T.incl O)) (r.comp j) σ g := by
  obtain ⟨W', ht, σ, g, hg⟩ := φ.exists_change (φ'.comp (T.incl W)) hr t
  let j : Hom (T.sub (subImage W')) ((T.sub W).sub W') :=
    ((T.incl (subImage W')).lift (U := W) fun ⟨_, y, _, e⟩ => e ▸ y.2).lift
      fun ⟨_, y, hy, e⟩ => by subst e; exact hy
  have hj : (T.incl W).comp (((T.sub W).incl W').comp j) = T.incl (subImage W') := by
    rw [incl_comp_lift, incl_comp_lift]
  have h := hg.comp j
  rw [comp_comp, comp_comp, hj] at h
  exact ⟨subImage W', ((T.sub W).incl W').comp j, σ, _, ⟨_, ht, rfl⟩, hj, h⟩

namespace TwistSection

open Supermanifold.OddFamily.Frame

theorem coeff_of_isChange (s : Y.TwistSection n U) {φ : Y.Frame T k} {φ' : Y.Frame T' k}
    {r : Hom T' T} {σ : Equiv.Perm (Fin k)} {g : Fin k → OddIsometry (T'.functions ⊤)}
    (h : IsChange φ φ' r σ g) (hφ : φ.IsOver U := by exact le_rfl)
    (hφ' : φ'.IsOver U := by exact le_rfl) :
    s.coeff φ' hφ' = twistFactor n σ g * r.onGlobal (s.coeff φ hφ) :=
  (s.coeff_change φ φ' r σ (fun i => lineIsometry r (g i)) h.1 h.2 hφ hφ').trans
    (congrArg (· * _) (multiplier_lineIsometry n r σ g))

/-- A section of the twist over `U` can be prescribed on frames: if the values are unique and follow
the changes of frames, and if each frame over `U` has a value near each point, then they come from a
section. -/
theorem exists_of_local (V : ∀ {T : Supermanifold.{u}} {k : ℕ}, Y.Frame T k → T.functions ⊤ → Prop)
    (hu : ∀ {T : Supermanifold.{u}} {k : ℕ} {φ : Y.Frame T k} {b b' : T.functions ⊤},
      V φ b → V φ b' → b = b')
    (hc : ∀ {T T' : Supermanifold.{u}} {k : ℕ} {φ : Y.Frame T k} {φ' : Y.Frame T' k} {f : Hom T' T}
      {σ : Equiv.Perm (Fin k)} {g : Fin k → OddIsometry (T'.functions ⊤)} {b : T.functions ⊤},
        IsChange φ φ' f σ g → V φ b → V φ' (twistFactor n σ g * f.onGlobal b))
    (hl : ∀ {T : Supermanifold.{u}} {k : ℕ} (φ : Y.Frame T k), φ.IsOver U → ∀ t : T.space,
      ∃ W : Opens T.space, t ∈ W ∧ ∃ b, V (φ.comp (T.incl W)) b) :
    ∃ s : Y.TwistSection n U, ∀ {T : Supermanifold.{u}} {k : ℕ} {φ : Y.Frame T k}
      {b : T.functions ⊤} (h : φ.IsOver U), V φ b → s.coeff φ h = b := by
  have hc' {T T' T'' : Supermanifold.{u}} {k : ℕ} {φ : Y.Frame T k} {i : Hom T' T} {j : Hom T'' T'}
      {l : Hom T'' T} (h : i.comp j = l) {b} (hb : V (φ.comp i) b) :
      V (φ.comp l) (j.onGlobal b) := by
    subst h
    have := hc (IsChange.of_comp (isChange_comp φ (i.comp j))) hb
    rwa [twistFactor_one, one_mul] at this
  have key {T : Supermanifold.{u}} {k : ℕ} (φ : Y.Frame T k) (hφ : φ.IsOver U) :
      ∃ b : T.functions ⊤, ∀ {R : Supermanifold.{u}} (f : Hom R T) (b' : R.functions ⊤),
        V (φ.comp f) b' → f.onGlobal b = b' := by
    choose W hW b hb using hl φ hφ
    obtain ⟨c, hc, -⟩ := existsUnique_onGlobal_incl (fun t => ⟨t, hW t⟩) b fun t t' =>
      hu (hc' (incl_comp_inclusion _) (hb t)) (hc' (incl_comp_inclusion _) (hb t'))
    refine ⟨c, fun {R} f b' hb' => eq_of_onGlobal_incl fun x => ?_⟩
    let O := Opens.comap f.toContinuousMap (W (f.toContinuousMap x))
    let f₁ : Hom (R.sub O) (T.sub (W (f.toContinuousMap x))) :=
      (f.comp (R.incl O)).lift fun y => y.2
    have e : (T.incl (W (f.toContinuousMap x))).comp f₁ = f.comp (R.incl O) := incl_comp_lift _ _
    refine ⟨O, hW _, ?_⟩
    rw [← Hom.onGlobal_comp_apply, ← e, Hom.onGlobal_comp_apply, hc]
    exact hu (hc' e (hb _)) (hc' rfl hb')
  choose B hB using @key
  refine ⟨⟨B, fun {T T' k} φ φ' f σ e hf he hφ hφ' => ?_⟩, fun {T k φ b} hφ h => ?_⟩
  · choose g hg using fun i => exists_eq_lineIsometry (e i)
    obtain rfl := funext hg
    have h : IsChange φ φ' f σ g := ⟨hf, he⟩
    refine eq_of_onGlobal_incl fun t => ?_
    obtain ⟨W, ht, b, hb⟩ := hl φ hφ (f.toContinuousMap t)
    let O := Opens.comap f.toContinuousMap W
    let f₁ : Hom (T'.sub O) (T.sub W) := (f.comp (T'.incl O)).lift fun y => y.2
    have e : (T.incl W).comp f₁ = f.comp (T'.incl O) := incl_comp_lift _ _
    refine ⟨O, ht, (hB φ' hφ' _ _ (hc (IsChange.of_comp (e ▸ h.comp (T'.incl O))) hb)).trans ?_⟩
    rw [multiplier_lineIsometry]
    refine Eq.trans ?_ (map_mul (T'.incl O).onGlobal.toAlgHom _ _).symm
    refine congrArg₂ (· * ·) (map_twistFactor _ _ _).symm ?_
    rw [← hB φ hφ _ _ hb, ← Hom.onGlobal_comp_apply, e, Hom.onGlobal_comp_apply]
  · have := hB φ hφ (.id T) _ (hc (isChange_comp φ _) h)
    rwa [twistFactor_one, one_mul, Hom.onGlobal_id_apply, Hom.onGlobal_id_apply] at this

/-- The values in other frames of a section of the twist with the coefficient `a` in the frame
`φ`. -/
inductive FrameValue (n : ℤ) (φ : Y.Frame P k) (a : P.functions ⊤) :
    ∀ {T : Supermanifold.{u}} {k' : ℕ}, Y.Frame T k' → T.functions ⊤ → Prop
  | mk {T : Supermanifold.{u}} {φ' : Y.Frame T k} {f : Hom T P} {σ : Equiv.Perm (Fin k)}
      {g : Fin k → OddIsometry (T.functions ⊤)} (h : IsChange φ φ' f σ g) :
      FrameValue n φ a φ' (twistFactor n σ g * f.onGlobal a)

/-- A function is the coefficient of a section over `U` in a frame over a covering `P` of `U` if and
only if it is compatible with the changes between pullbacks of the frame. -/
theorem exists_coeff_eq_iff (φ : Y.Frame P k) (hP : ∀ {T : Supermanifold.{u}} (f : Hom T S)
      (_ : ⊤ ≤ Opens.comap f.toContinuousMap U) (t : T.space), ∃ W : Opens T.space, t ∈ W ∧
        ∃ r : Hom (T.sub W) P, φ.base.comp r = f.comp (T.incl W)) (a : P.functions ⊤)
    (hφ : φ.IsOver U := by exact le_rfl) :
    (∃ s : Y.TwistSection n U, s.coeff φ hφ = a) ↔ ∀ {T : Supermanifold.{u}} {φ' : Y.Frame T k}
      {f f' : Hom T P} {σ σ' : Equiv.Perm (Fin k)} {g g' : Fin k → OddIsometry (T.functions ⊤)},
        IsChange φ φ' f σ g → IsChange φ φ' f' σ' g' →
          twistFactor n σ g * f.onGlobal a = twistFactor n σ' g' * f'.onGlobal a := by
  constructor
  · rintro ⟨s, rfl⟩ T φ' f f' σ σ' g g' h h'
    have hφ' : φ'.IsOver U := fun t _ => h.1 ▸ hφ (x := f.toContinuousMap t) trivial
    exact (s.coeff_of_isChange h hφ hφ').symm.trans (s.coeff_of_isChange h' hφ hφ')
  · intro ha
    have hc {T T' : Supermanifold.{u}} {k' : ℕ} {φ₁ : Y.Frame T k'} {φ₂ : Y.Frame T' k'}
        {f : Hom T' T} {σ : Equiv.Perm (Fin k')} {g : Fin k' → OddIsometry (T'.functions ⊤)}
        {b : T.functions ⊤} (h : IsChange φ₁ φ₂ f σ g) (hb : FrameValue n φ a φ₁ b) :
        FrameValue n φ a φ₂ (twistFactor n σ g * f.onGlobal b) := by
      cases hb with | mk h' => ?_
      rename_i f' σ' g'
      have e : twistFactor n (σ' * σ) (fun i => (g' (σ i)).map f.onGlobal * g i) *
          (f'.comp f).onGlobal a =
            twistFactor n σ g * f.onGlobal (twistFactor n σ' g' * f'.onGlobal a) := by
        rw [twistFactor_mul σ σ' g fun i => (g' i).map f.onGlobal, mul_assoc,
          Hom.onGlobal_comp_apply]
        exact congrArg (_ * ·) ((congrArg (· * _) (map_twistFactor _ _ _).symm).trans
          (map_mul f.onGlobal.toAlgHom _ _).symm)
      exact e ▸ .mk (h'.trans h)
    have hl {T : Supermanifold.{u}} {k' : ℕ} (φ' : Y.Frame T k') (hφ' : φ'.IsOver U)
        (t : T.space) :
        ∃ W : Opens T.space, t ∈ W ∧ ∃ b, FrameValue n φ a (φ'.comp (T.incl W)) b := by
      obtain ⟨W, ht, r, hr⟩ := hP φ'.base hφ' t
      obtain rfl : k' = k := φ.card_eq (φ'.comp (T.incl W)) hr.symm ⟨t, ht⟩
      obtain ⟨O, _, _, _, hO, -, h⟩ := φ.exists_change_incl φ' hr.symm ⟨t, ht⟩
      exact ⟨O, hO, _, .mk h⟩
    obtain ⟨s, hs⟩ := exists_of_local (n := n) (fun φ' b => FrameValue n φ a φ' b)
      (fun {_ _ _ _ _} => by rintro ⟨h⟩ ⟨h'⟩; exact ha h h') hc hl
    have h₁ : IsChange φ φ (.id P) 1 fun _ => 1 :=
      ⟨rfl, fun i => (congrArg (φ.map i).map.comp (oddLineMap_id P)).symm⟩
    refine ⟨s, (hs hφ (.mk h₁)).trans ?_⟩
    rw [twistFactor_one, one_mul, Hom.onGlobal_id_apply]

theorem coeff_eq_of_eq {s s' : Y.TwistSection n U} {φ : Y.Frame T k} {hφ : φ.IsOver U}
    (h : s.coeff φ hφ = s'.coeff φ hφ) (φ' : Y.Frame T' k') {r : Hom T' T}
    (hr : φ'.base = φ.base.comp r) (hφ' : φ'.IsOver U := by exact le_rfl) :
    s.coeff φ' hφ' = s'.coeff φ' hφ' :=
  eq_of_onGlobal_incl fun t => by
    obtain rfl : k' = k := φ.card_eq φ' hr t
    obtain ⟨W, ht, σ, g, hg⟩ := φ.exists_change φ' hr t
    have hW : (φ'.comp (T'.incl W)).IsOver U := fun t _ => hφ' (x := t.1) trivial
    refine ⟨W, ht, ?_⟩
    rw [← s.coeff_comp φ' _ hφ' hW, ← s'.coeff_comp φ' _ hφ' hW, s.coeff_of_isChange hg hφ hW,
      s'.coeff_of_isChange hg hφ hW, h]

/-- A section of the twist over `U` is determined by its coefficients in frames over the members of
an open cover of `U`. -/
theorem ext_of_frames {s s' : Y.TwistSection n U} (h : ∀ x ∈ U, ∃ (V : Opens S.space) (k : ℕ)
    (φ : Y.Frame (S.sub V) k) (hφ : φ.IsOver U), x ∈ V ∧ φ.base = S.incl V ∧
      s.coeff φ hφ = s'.coeff φ hφ) : s = s' := by
  refine ext fun {T k} φ' hφ' => eq_of_onGlobal_incl fun t => ?_
  obtain ⟨V, k', φ, hφU, hV, hφ, e⟩ := h (φ'.base.toContinuousMap t) (hφ' trivial)
  have hW : (φ'.comp (T.incl (Opens.comap φ'.base.toContinuousMap V))).IsOver U :=
    fun t _ => hφ' (x := t.1) trivial
  refine ⟨Opens.comap φ'.base.toContinuousMap V, hV, ?_⟩
  rw [← s.coeff_comp φ' _ hφ' hW, ← s'.coeff_comp φ' _ hφ' hW]
  exact coeff_eq_of_eq e _ (r := (φ'.base.comp (T.incl _)).lift fun x => x.2)
    (hφ ▸ (incl_comp_lift _ _).symm) hW

/-- Let `φ` be a frame over a supermanifold that is mapped isomorphically to `U`.  Then the sections
of the twist over `U` are the functions on this supermanifold, so the twist is a line. -/
theorem bijective_coeff_of_existsUnique (n : ℤ) (φ : Y.Frame P k) (hφ : φ.IsOver U)
    (h : ∀ {T : Supermanifold.{u}} (f : Hom T S), ⊤ ≤ Opens.comap f.toContinuousMap U →
      ∃! r : Hom T P, φ.base.comp r = f) :
    Function.Bijective fun s : Y.TwistSection n U => s.coeff φ hφ := by
  refine ⟨fun s s' e => ext fun φ' hφ' => ?_, fun a => (exists_coeff_eq_iff φ (fun f hf t =>
    ⟨⊤, trivial, ?_⟩) a hφ).2 fun {T φ' f f' σ σ' g g'} h₁ h₂ => ?_⟩
  · obtain ⟨r, hr, -⟩ := h φ'.base hφ'
    exact coeff_eq_of_eq e φ' hr.symm hφ'
  · obtain ⟨r, rfl, -⟩ := h f hf
    exact ⟨r.comp (incl _ ⊤), rfl⟩
  · obtain rfl : f = f' := (h (φ.base.comp f) fun t _ =>
      hφ (x := f.toContinuousMap t) trivial).unique rfl (h₂.1.symm.trans h₁.1)
    rw [h₁.twistFactor_eq h₂]

/-- The sections of the twist on a family with a frame are the functions on the parameters. -/
theorem bijective_coeff (n : ℤ) (φ : Y.Frame S k) (hφ : φ.base = .id S) :
    Function.Bijective fun s : Y.TwistSection n => s.coeff φ :=
  bijective_coeff_of_existsUnique n φ le_rfl fun f _ => hφ ▸ ⟨f, rfl, fun _ h => h⟩

/-- On a family with a frame there is a section of the twist with a given coefficient. -/
theorem exists_coeff_eq (n : ℤ) (φ : Y.Frame S k) (hφ : φ.base = .id S) (a : S.functions ⊤) :
    ∃ s : Y.TwistSection n, s.coeff φ = a :=
  (bijective_coeff n φ hφ).2 a

/-- The sections of the twist over an open set with a frame are the functions on this set. -/
theorem bijective_coeff_sub (n : ℤ) (φ : Y.Frame (S.sub U) k) (hφ : φ.base = S.incl U)
    (h : φ.IsOver U) : Function.Bijective fun s : Y.TwistSection n U => s.coeff φ h :=
  bijective_coeff_of_existsUnique n φ h fun f hf => hφ ▸ ⟨f.lift fun _ => hf trivial,
    incl_comp_lift _ _, fun _ h => incl_comp_injective (h.trans (incl_comp_lift _ _).symm)⟩

/-- In even degree the coefficient does not depend on the frame. -/
theorem coeff_of_even (hn : Even n) (s : Y.TwistSection n U) (φ : Y.Frame T k)
    (φ' : Y.Frame T' k') {r : Hom T' T} (hr : φ'.base = φ.base.comp r)
    (hφ : φ.IsOver U := by exact le_rfl) (hφ' : φ'.IsOver U := by exact le_rfl) :
    s.coeff φ' hφ' = r.onGlobal (s.coeff φ hφ) :=
  eq_of_onGlobal_incl fun t => by
    obtain rfl : k' = k := φ.card_eq φ' hr t
    obtain ⟨W, ht, σ, g, hg⟩ := φ.exists_change φ' hr t
    have hW : (φ'.comp (T'.incl W)).IsOver U := fun t _ => hφ' (x := t.1) trivial
    refine ⟨W, ht, ?_⟩
    rw [← s.coeff_comp φ' _ hφ' hW, s.coeff_of_isChange hg hφ hW, twistFactor_of_even hn, one_mul,
      Hom.onGlobal_comp_apply]

/-- The section of an even power of the twist given by a function on the parameters. -/
def ofFunction (hn : Even n) (Y : OddFamily S) (a : S.functions U) : Y.TwistSection n U where
  coeff φ h := φ.base.pullTo h a
  coeff_change φ φ' f σ e hb _ h h' := by
    choose g hg using fun i => exists_eq_lineIsometry (e i)
    rw [funext hg, multiplier_lineIsometry, pullTo_eq hb h]
    exact ((congrArg (· * _) (twistFactor_of_even hn σ g)).trans (one_mul _)).symm

/-- The sections of an even power of the twist over an open set are the functions on this set, if
the family is proper. -/
theorem bijective_ofFunction (hn : Even n) (hY : IsProperMap Y.proj.toContinuousMap) :
    Function.Bijective (ofFunction (U := U) hn Y) := by
  choose V k φ hV hφ using exists_frame hY
  let W (x : U) : Opens S.space := V x.1 ⊓ U
  let ψ (x : U) : Y.Frame (S.sub (W x)) (k x.1) := (φ x.1).comp (S.inclusion inf_le_left)
  have hψ (x : U) : (ψ x).base = S.incl (W x) :=
    (congrArg (Hom.comp · _) (hφ x.1)).trans (incl_comp_inclusion _)
  have hWU (x : U) : W x ≤ U := inf_le_right
  have hU (x : U) : (ψ x).IsOver U := by
    rw [Frame.IsOver, hψ]
    exact fun t _ => hWU x t.2
  have hc (a : S.functions U) (x : U) : (ofFunction hn Y a).coeff (ψ x) (hU x) =
      S.restrict (subImage_top_le (hWU x)) a :=
    (congrArg (fun f : SuperCommAlgebra.Hom _ _ => f a) (Hom.pullTo_congr (hψ x) _ fun t _ =>
      hWU x t.2)).trans (S.restrict_restrict _ _ _)
  have key (s : Y.TwistSection n U) := existsUnique_restrict_subImage hWU
    (fun x hx => ⟨⟨x, hx⟩, hV x, hx⟩) (fun x => s.coeff (ψ x) (hU x)) fun x y => by
      have e : ((ψ x).comp (S.inclusion (inf_le_left : W x ⊓ W y ≤ W x))).base =
          (ψ y).base.comp (S.inclusion inf_le_right) :=
        ((congrArg (Hom.comp · _) (hψ x)).trans (incl_comp_inclusion _)).trans
          ((congrArg (Hom.comp · _) (hψ y)).trans (incl_comp_inclusion _)).symm
      have h : ((ψ x).comp (S.inclusion (inf_le_left : W x ⊓ W y ≤ W x))).IsOver U :=
        fun t _ => hU x (show (⟨t.1, t.2.1⟩ : W x) ∈ (⊤ : Opens (W x)) from trivial)
      exact (s.coeff_comp (ψ x) _ (hU x) h).symm.trans (s.coeff_of_even hn (ψ y) _ e (hU y) h)
  refine ⟨fun a b h => (key (ofFunction hn Y a)).unique (fun x => (hc a x).symm) fun x => ?_,
    fun s => ?_⟩
  · exact (hc b x).symm.trans (congrArg (fun s : Y.TwistSection n U => s.coeff (ψ x) (hU x)) h.symm)
  · obtain ⟨a, ha, -⟩ := key s
    exact ⟨a, ext_of_frames fun x hx => ⟨W ⟨x, hx⟩, k x, ψ ⟨x, hx⟩, hU ⟨x, hx⟩, ⟨hV x, hx⟩,
      hψ ⟨x, hx⟩, (hc a ⟨x, hx⟩).trans (ha ⟨x, hx⟩)⟩⟩

end TwistSection

end OddFamily

end Supermanifold

end
