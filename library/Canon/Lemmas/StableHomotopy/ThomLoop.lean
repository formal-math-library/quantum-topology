import Canon.AlgebraicTopology.StableHomotopy.SignTwist
import Canon.AlgebraicTopology.StableHomotopy.Suspension
import Canon.Lemmas.StableHomotopy.LoopSuspension
import Canon.Lemmas.StableHomotopy.ShiftOne
import Canon.Lemmas.StableHomotopy.ThomLine

/-!
# Maps of Thom spectra made of lines read as loop coordinates

The map `Thom ∧ S¹ → Thom[1]` that makes the circle a new coordinate, the map
`Thom → Ω^σ Thom'[1]` that makes the line of the last vector of a frame a loop coordinate, and the
map of Thom spectra that appends coordinate vectors to the frames. All three commute with the
stabilization maps.

## Main definitions

* `StiefelThom.suspensionToShift`, `StiefelThom.reflectionSplitLoop`,
  `StiefelThom.spectrumExtend`.
-/

open Matrix CategoryTheory
open scoped unitInterval

noncomputable section

namespace StiefelThom

variable {Γ Γ' P P' : Type} [Group Γ] [Group Γ'] [MulAction Γ P] [MulAction Γ' P'] {c : Bool}
  {q n N : ℕ}

/-! ### The circle as a new coordinate -/

/-- The map of Thom spaces with a time that makes the time the height on a new coordinate. -/
def Space.insertLine (ρ : Γ →* orthogonalGroup (Fin n) ℝ) (p : Space ρ P c n q × I) :
    Space ρ P c n (q + 1) :=
  Quotient.map' (Sum.map (Disc.insertLine p.2) id) (by
    rintro a b (h | ⟨γ, rfl⟩)
    · refine Or.inl ⟨?_, ?_⟩
      · rcases a with x | u
        exacts [Disc.insertLine_isCollapsed _ x (Or.inr (Or.inr h.1)), trivial]
      · rcases b with x | u
        exacts [Disc.insertLine_isCollapsed _ x (Or.inr (Or.inr h.2)), trivial]
    · refine Or.inr ⟨γ, ?_⟩
      rcases a with x | u
      · exact congrArg Sum.inl (Disc.insertLine_smul ρ p.2 γ x).symm
      · rfl) p.1

theorem Space.insertLine_eq_base (ρ : Γ →* orthogonalGroup (Fin n) ℝ) (z : Space ρ P c n q)
    (t : I) (h : z = Space.base ρ ∨ t ∈ ({0, 1} : Set I)) :
    Space.insertLine ρ (z, t) = Space.base ρ := by
  rcases h with rfl | h
  · rfl
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine Space.mk_eq_base (Disc.insertLine_isCollapsed t x ?_)
      rcases h with h | h
      exacts [Or.inl h, Or.inr (Or.inl h)]
    · rfl

variable [TopologicalSpace P]

theorem Space.continuous_insertLine (ρ : Γ →* orthogonalGroup (Fin n) ℝ) :
    Continuous (Space.insertLine ρ : Space ρ P c n q × I → Space ρ P c n (q + 1)) := by
  refine isQuotientMap_quotient_mk'.continuous_lift_prod_left ?_
  have h' : Continuous (Sum.map (fun p : Disc P c q n n × I => Disc.insertLine p.2 p.1)
      (fun p : Unit × I => p.1) ∘
        (Homeomorph.sumProdDistrib : (Disc P c q n n ⊕ Unit) × I ≃ₜ _)) :=
    ((Disc.continuous_insertLine.comp continuous_swap).sumMap continuous_fst).comp
      (Homeomorph.continuous _)
  refine (continuous_quotient_mk'.comp h').congr ?_
  rintro ⟨x | u, t⟩ <;> rfl

variable (P c) in
/-- The map `Thom ∧ S¹ → Thom[1]` that makes the circle a new coordinate in front of the first
ones: `[[p, A, v], t] ↦ [p, (0, A), (h, v)]` with `h = (2t - 1)√(1 - |v|²)`. -/
def suspensionToShift (ρ : Γ →* orthogonalGroup (Fin n) ℝ) :
    (spectrum ρ P c n).suspension ⟶ (spectrum ρ P c n).shiftOne where
  app q := ⟨Quot.lift (Space.insertLine (q := q) ρ) fun _ _ h =>
      (Space.insertLine_eq_base ρ _ _ h.1).trans (Space.insertLine_eq_base ρ _ _ h.2).symm,
    continuous_quot_lift _ (Space.continuous_insertLine ρ)⟩
  app_base _ := Space.insertLine_eq_base ρ _ _ (Or.inl rfl)
  app_structMap q u := Quot.ind fun ⟨z, t⟩ => by
    induction z using Quotient.inductionOn with
    | _ a =>
      rcases a with x | v
      · exact congrArg (Space.mk ρ) (Disc.insertLine_raise t u x)
      · rfl

/-! ### The line of the last vector as a loop coordinate -/

variable [TopologicalSpace P']

section Split

variable (h : N = n + 1) {ρ : Γ →* orthogonalGroup (Fin N) ℝ}
  {ρ' : Γ' →* orthogonalGroup (Fin n) ℝ} {φ : Γ →* Γ'} {ε : Γ →* ℤˣ}
  (hρ : IsSplitBlock h ρ ρ' φ ε) {f : P → P'} (hf : ∀ γ p, f (γ • p) = φ γ • f p)
  {sgn : P → ℤˣ} (hsgn : ∀ γ p, sgn (γ • p) = ε γ * sgn p)

omit [TopologicalSpace P] [TopologicalSpace P'] in
include hρ hf hsgn in
/-- The lines of the last vectors respect the collapse and the actions. -/
theorem Space.splitLine_rel (t : I) (a b : Disc P true q N N ⊕ Unit) (hab : Rel ρ a b) :
    Rel ρ' (Sum.map (Disc.splitLine h f sgn t) id a) (Sum.map (Disc.splitLine h f sgn t) id b) := by
  rcases hab with hab | ⟨γ, rfl⟩
  · refine Or.inl ⟨?_, ?_⟩
    · rcases a with x | u
      exacts [Disc.splitLine_isCollapsed h f sgn _ x (Or.inr (Or.inr hab.1)), trivial]
    · rcases b with x | u
      exacts [Disc.splitLine_isCollapsed h f sgn _ x (Or.inr (Or.inr hab.2)), trivial]
  · refine Or.inr ⟨φ γ, ?_⟩
    rcases a with x | u
    · exact congrArg Sum.inl (Disc.splitLine_smul h hρ hf hsgn t γ x).symm
    · rfl

/-- The map of Thom spaces with a time that makes the time the height on the line of the last
vector of the frame. -/
def Space.splitLine (p : Space ρ P true N q × I) : Space ρ' P' true n (q + 1) :=
  Quotient.map' (Sum.map (Disc.splitLine h f sgn p.2) id)
    (Space.splitLine_rel h hρ hf hsgn p.2) p.1

omit [TopologicalSpace P] [TopologicalSpace P'] in
theorem Space.splitLine_eq_base (z : Space ρ P true N q) (t : I)
    (ht : z = Space.base ρ ∨ t = 0 ∨ t = 1) :
    Space.splitLine h hρ hf hsgn (z, t) = Space.base ρ' := by
  rcases ht with rfl | ht
  · rfl
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · refine Space.mk_eq_base (Disc.splitLine_isCollapsed h f sgn t x ?_)
      rcases ht with ht | ht
      exacts [Or.inl ht, Or.inr (Or.inl ht)]
    · rfl

omit [TopologicalSpace P] [TopologicalSpace P'] in
/-- An automorphism of the points over `f` that reverses the sign reverses the time. -/
theorem Space.splitLine_map {g : P → P} (hg : ∀ γ p, g (γ • p) = γ • g p)
    (hfg : ∀ p, f (g p) = f p) (hs : ∀ p, sgn (g p) = -sgn p) (z : Space ρ P true N q) (t : I) :
    Space.splitLine h hρ hf hsgn (Space.map (φ := MonoidHom.id Γ) (fun _ => rfl) hg z, t) =
      Space.splitLine h hρ hf hsgn (z, unitInterval.symm t) := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact congrArg (Space.mk ρ') (Disc.splitLine_map h f sgn hfg hs t x)
    · rfl

variable (hfc : Continuous f) (hsgnc : Continuous sgn)

include hfc hsgnc in
theorem Space.continuous_splitLine :
    Continuous (Space.splitLine h hρ hf hsgn :
      Space ρ P true N q × I → Space ρ' P' true n (q + 1)) := by
  refine isQuotientMap_quotient_mk'.continuous_lift_prod_left ?_
  have h' : Continuous (Sum.map (fun p : Disc P true q N N × I => Disc.splitLine h f sgn p.2 p.1)
      (fun p : Unit × I => p.1) ∘
        (Homeomorph.sumProdDistrib : (Disc P true q N N ⊕ Unit) × I ≃ₜ _)) :=
    (((Disc.continuous_splitLine h hfc hsgnc).comp continuous_swap).sumMap continuous_fst).comp
      (Homeomorph.continuous _)
  refine (continuous_quotient_mk'.comp h').congr ?_
  rintro ⟨x | u, t⟩ <;> rfl

end Split

section Reflection

variable {Γ₁ : Type} [Group Γ₁] [TopologicalSpace Γ₁] (h : N = n + 1)
  {ρ : Γ →* orthogonalGroup (Fin N) ℝ} {ρ' : Γ' →* orthogonalGroup (Fin n) ℝ} {φ : Γ →* Γ'}
  {ε : Γ →* ℤˣ} {φ₁ : Γ →* Γ₁} (hρ : IsSplitBlock h ρ ρ' φ ε) {f : MilnorJoin Γ₁ → P'}
  (hf : ∀ γ e, f (φ₁ γ • e) = φ γ • f e) (hfc : Continuous f)

/-- The map out of the Thom spectrum with reflection of the spaces `EΓ₁ × {±1}` to the maps out of
`S^σ` into `Thom'[1]` with trivial action that drops the last vector of the frame and makes its
line, oriented by the factor `{±1}`, the loop coordinate: the loop of `[(e, s), A, v]` is
`t ↦ [f e, (a_j)_{j < n}, v + s h a_n]` with `h = (2t - 1)√(1 - |v|²)`. The reflection reverses
the loops. -/
def reflectionSplitLoop :
    reflectionSpectrum ε ρ φ₁ true N ⟶
      ((GSpectrum.trivial ℤˣ).obj (spectrum ρ' P' true n).shiftOne).signLoop where
  hom :=
    { app := fun q =>
        { toFun := fun z =>
            { toFun := fun t => Space.splitLine h hρ (fun γ p => hf γ p.1)
                (sgn := fun p : ReflectionJoin ε φ₁ => p.2) (fun _ _ => rfl) (z, t)
              continuous_toFun := (Space.continuous_splitLine h hρ (P := ReflectionJoin ε φ₁)
                (fun γ p => hf γ p.1) (sgn := fun p => p.2) (fun _ _ => rfl)
                    (hfc.comp continuous_fst)
                continuous_snd).comp (continuous_const.prodMk continuous_id)
              source' := Space.splitLine_eq_base h hρ (P := ReflectionJoin ε φ₁)
                (fun γ p => hf γ p.1) (sgn := fun p => p.2) (fun _ _ => rfl) z _
                    (Or.inr (Or.inl rfl))
              target' := Space.splitLine_eq_base h hρ (P := ReflectionJoin ε φ₁)
                (fun γ p => hf γ p.1) (sgn := fun p => p.2) (fun _ _ => rfl) z _
                    (Or.inr (Or.inr rfl)) }
          continuous_toFun := Path.continuous_uncurry_iff.1
            (Space.continuous_splitLine h hρ (P := ReflectionJoin ε φ₁)
                (fun γ p => hf γ p.1) (sgn := fun p => p.2) (fun _ _ => rfl)
                    (hfc.comp continuous_fst) continuous_snd) }
      app_base := fun _ => Path.ext (funext fun _ => rfl)
      app_structMap := fun q u z => Path.ext (funext fun t => by
        induction z using Quotient.inductionOn with
        | _ a =>
          rcases a with x | v
          · exact congrArg (Space.mk ρ') (Disc.splitLine_raise h _ _ t u x)
          · rfl) }
  hom_act q g x := Path.ext (funext fun t => by
    rcases Int.units_eq_one_or g with rfl | rfl
    · exact congrArg (fun y => Space.splitLine h hρ (fun γ p => hf γ p.1) (fun _ _ => rfl) (y, t))
        ((reflectionSpectrum ε ρ φ₁ true N).act_one q x)
    · exact Space.splitLine_map h hρ (fun γ p => hf γ p.1) (fun _ _ => rfl)
        (fun γ p => ReflectionJoin.translate_smul ε φ₁ (-1) γ p) (fun _ => rfl)
        (fun p => neg_one_mul p.2) x t)

end Reflection

/-! ### Appended coordinate vectors -/

section Extend

variable (h : n ≤ N) {ρ : Γ →* orthogonalGroup (Fin n) ℝ} {ρ' : Γ' →* orthogonalGroup (Fin N) ℝ}
  {φ : Γ →* Γ'} (hρ : ∀ γ, (ρ' (φ γ)).1 = extendMatrix h (ρ γ).1) {f : P → P'}
  (hf : ∀ γ p, f (γ • p) = φ γ • f p)

/-- The map of Thom spaces that appends coordinate vectors to the frames. -/
def Space.extend : Space ρ P c n q → Space ρ' P' c N q :=
  Quotient.map' (Sum.map (Disc.extend h f) id) (by
    rintro a b (hab | ⟨γ, rfl⟩)
    · refine Or.inl ⟨?_, ?_⟩
      · rcases a with x | u
        exacts [Disc.extend_isCollapsed h f x hab.1, trivial]
      · rcases b with x | u
        exacts [Disc.extend_isCollapsed h f x hab.2, trivial]
    · refine Or.inr ⟨φ γ, ?_⟩
      rcases a with x | u
      · exact congrArg Sum.inl (Disc.extend_smul h hρ hf γ x).symm
      · rfl)

variable (c) in
/-- The map of Thom spectra `[p, A, v] ↦ [f p, (A, e), (v, 0)]` that appends coordinate vectors to
the frames, for `ρ' (φ γ) = diag(ρ γ, 1)`. -/
def spectrumExtend (hfc : Continuous f) : spectrum ρ P c n ⟶ spectrum ρ' P' c N where
  app _ := ⟨Space.extend h hρ hf,
    Continuous.quotient_map' ((Disc.continuous_extend h hfc).sumMap continuous_id) _⟩
  app_base _ := rfl
  app_structMap q u z := by
    induction z using Quotient.inductionOn with
    | _ a =>
      rcases a with x | v
      · exact congrArg (Space.mk ρ') (Disc.extend_raise h f u x)
      · rfl

end Extend

/-! ### Compatibility with stabilization -/

section Stab

variable {Γ₁ Γ₁' P₁ P₁' : Type} [Group Γ₁] [Group Γ₁'] [MulAction Γ₁ P₁] [MulAction Γ₁' P₁']
  [TopologicalSpace P₁] [TopologicalSpace P₁']

/-- Appended coordinate vectors commute with stabilization. -/
theorem spectrumExtend_stab (h : n ≤ N) {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
    {ρ' : Γ' →* orthogonalGroup (Fin N) ℝ} {φ : Γ →* Γ'}
    (hρ : ∀ γ, (ρ' (φ γ)).1 = extendMatrix h (ρ γ).1) {f : P → P'}
    (hf : ∀ γ p, f (γ • p) = φ γ • f p) (hfc : Continuous f)
    {ρ₁ : Γ₁ →* orthogonalGroup (Fin (n + 1)) ℝ} {ρ₁' : Γ₁' →* orthogonalGroup (Fin (N + 1)) ℝ}
    {φ₁ : Γ₁ →* Γ₁'}
    (hρ₁ : ∀ γ, (ρ₁' (φ₁ γ)).1 = extendMatrix (Nat.succ_le_succ h) (ρ₁ γ).1) {f₁ : P₁ → P₁'}
    (hf₁ : ∀ γ p, f₁ (γ • p) = φ₁ γ • f₁ p) (hf₁c : Continuous f₁) {ι : Γ →* Γ₁}
    {ι' : Γ' →* Γ₁'}
    (hι : ∀ γ, (ρ₁ (ι γ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρ γ))
    (hι' : ∀ γ, (ρ₁' (ι' γ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) = succDiag (ρ' γ))
    {g : P → P₁} (hg : ∀ γ p, g (γ • p) = ι γ • g p) (hgc : Continuous g)
    {g' : P' → P₁'} (hg' : ∀ γ p, g' (γ • p) = ι' γ • g' p) (hg'c : Continuous g')
    (hfg : ∀ p, f₁ (g p) = g' (f p)) :
    spectrumStab hι hg hgc c ≫ spectrumExtend c (Nat.succ_le_succ h) hρ₁ hf₁ hf₁c =
      spectrumExtend c h hρ hf hfc ≫ spectrumStab hι' hg' hg'c c :=
  SequentialSpectrum.hom_ext fun q z => by
    induction z using Quotient.inductionOn with
    | _ a =>
      rcases a with x | v
      · exact congrArg (Space.mk ρ₁') (Disc.extend_stab h hfg x)
      · rfl

end Stab

end StiefelThom
