/-
States with prescribed surface data.
-/
import Canon.Lemmas.OpenClosedTFT.Data.Generation
import Canon.Lemmas.OpenClosedTFT.Data.Wiring
import Canon.Lemmas.OpenClosedTFT.Marked.WordCalculus
import Canon.Lemmas.OpenClosedTFT.Marked.WordPermutation
import Canon.Lemmas.OpenClosedTFT.Transformation.Family

/-!
# States with prescribed data

For a class of morphisms of `2Cob^ext` closed under composition and tensor products, the data
which are those of a state in the class, under every naming of their pieces by the letters of a
word, are closed under isomorphism, renaming and disjoint union; with a pairing of two letters in
the class they are closed under gluing two pieces of that kind.

## Main definitions and results

* `OpenClosedWord.exists_word`: words with any finite sets of circles and intervals.
* `OpenClosedWord.HasStates W d`: every naming of `d` is the datum of a state in `W`.
* `OpenClosedWord.HasStates.cap`: gluing along a wiring in `W`.
-/

open CategoryTheory MonoidalCategory OpenClosedTFT Equiv

noncomputable section

namespace OpenClosedTFT.SurfaceDatum

variable {γ γ' γ'' α α' α'' : Type}

/-- Renamings of isomorphic data are isomorphic. -/
def Iso.map {d e : SurfaceDatum.{0, 0, 0} γ α} (x : Iso d e) (f : γ ≃ γ') (g : α ≃ α') :
    Iso (d.relabel f g) (e.relabel f g) where
  compEquiv := x.compEquiv
  circ_eq _ := x.circ_eq _
  intv_eq _ := x.intv_eq _
  succ_eq := congrArg g.permCongr x.succ_eq
  windows_eq := x.windows_eq
  genus_eq := x.genus_eq

/-- Two renamings in a row are one renaming. -/
def relabelTransIso (d : SurfaceDatum.{0, 0, 0} γ α) (f : γ ≃ γ') (g : α ≃ α') (f' : γ' ≃ γ'')
    (g' : α' ≃ α'') :
    Iso ((d.relabel f g).relabel f' g') (d.relabel (f.trans f') (g.trans g')) where
  compEquiv := Equiv.refl _
  circ_eq _ := rfl
  intv_eq _ := rfl
  succ_eq := Equiv.ext fun _ => rfl
  windows_eq _ := rfl
  genus_eq _ := rfl

end OpenClosedTFT.SurfaceDatum

namespace OpenClosedWord

open SurfaceDatum (connected cylinderDatum IsWiring)

/-- Every pair of finite types is that of the circles and the intervals of a word. -/
theorem exists_word (γ α : Type) [Finite γ] [Finite α] :
    ∃ m : OpenClosedWord, Nonempty (γ ≃ Circles m.seq) ∧ Nonempty (α ≃ Intervals m.seq) := by
  have hc₀ : IsEmpty (Circles ([] : List (Fin 2))) := inferInstanceAs (IsEmpty Empty)
  have hi₀ : IsEmpty (Intervals ([] : List (Fin 2))) := inferInstanceAs (IsEmpty Empty)
  have h : ∀ p q : ℕ, ∃ l : List (Fin 2),
      Nonempty (Fin p ≃ Circles l) ∧ Nonempty (Fin q ≃ Intervals l) := by
    intro p
    induction p with
    | zero =>
      intro q
      induction q with
      | zero => exact ⟨[], ⟨Equiv.equivOfIsEmpty _ _⟩, ⟨Equiv.equivOfIsEmpty _ _⟩⟩
      | succ q ih =>
        obtain ⟨l, ⟨ec⟩, ⟨ea⟩⟩ := ih
        have : IsEmpty (PLift ((1 : Fin 2) = 0)) := ⟨fun h => absurd h.down (by decide)⟩
        have : Unique (PLift ((1 : Fin 2) = 1)) := ⟨⟨⟨rfl⟩⟩, fun _ => rfl⟩
        exact ⟨1 :: l, ⟨ec.trans (Equiv.emptySum _ _).symm⟩,
          ⟨(finSumFinEquiv (m := 1) (n := q)).symm.trans
            ((Equiv.ofUnique _ _).sumCongr ea) |> (finCongr (Nat.add_comm q 1)).trans⟩⟩
    | succ p ih =>
      intro q
      obtain ⟨l, ⟨ec⟩, ⟨ea⟩⟩ := ih q
      have : IsEmpty (PLift ((0 : Fin 2) = 1)) := ⟨fun h => absurd h.down (by decide)⟩
      have : Unique (PLift ((0 : Fin 2) = 0)) := ⟨⟨⟨rfl⟩⟩, fun _ => rfl⟩
      exact ⟨0 :: l, ⟨(finSumFinEquiv (m := 1) (n := p)).symm.trans
          ((Equiv.ofUnique _ _).sumCongr ec) |> (finCongr (Nat.add_comm p 1)).trans⟩,
        ⟨ea.trans (Equiv.emptySum _ _).symm⟩⟩
  obtain ⟨l, ⟨ec⟩, ⟨ea⟩⟩ := h (Nat.card γ) (Nat.card α)
  exact ⟨⟨l⟩, ⟨(Finite.equivFin γ).trans ec⟩, ⟨(Finite.equivFin α).trans ea⟩⟩

/-- The names of the circles of a state. -/
def stateCircles {γ : Type} {m : OpenClosedWord} (e : γ ≃ Circles m.seq) :
    γ ≃ HomCircles (𝟙_ OpenClosedWord) m :=
  e.trans (Equiv.emptySum Empty _).symm

/-- The names of the intervals of a state. -/
def stateIntervals {α : Type} {m : OpenClosedWord} (e : α ≃ Intervals m.seq) :
    α ≃ HomIntervals (𝟙_ OpenClosedWord) m :=
  e.trans (Equiv.emptySum Empty _).symm

section Names

variable {γ α : Type} {m : OpenClosedWord} (e : γ ≃ Circles m.seq) (e' : α ≃ Intervals m.seq)

/-- A state's circles are those of its target. -/
@[simp]
theorem stateCircles_apply (c : γ) : stateCircles e c = Sum.inr (e c) := rfl

/-- The circle with a given name in the target. -/
@[simp]
theorem stateCircles_symm_inr (c : Circles m.seq) :
    (stateCircles e).symm (Sum.inr c) = e.symm c := rfl

/-- A state's intervals are those of its target. -/
@[simp]
theorem stateIntervals_apply (a : α) : stateIntervals e' a = Sum.inr (e' a) := rfl

/-- The interval with a given name in the target. -/
@[simp]
theorem stateIntervals_symm_inr (a : Intervals m.seq) :
    (stateIntervals e').symm (Sum.inr a) = e'.symm a := rfl

end Names

/-- Every datum equal to `d` up to the names of the pieces is that of a state in `W`. -/
def HasStates (W : MorphismProperty OpenClosedWord) ⦃γ α : Type⦄
    (d : SurfaceDatum.{0, 0, 0} γ α) : Prop :=
  ∀ (m : OpenClosedWord) (ec : γ ≃ Circles m.seq) (ea : α ≃ Intervals m.seq),
    ∃ f : 𝟙_ OpenClosedWord ⟶ m, W f ∧
      HasData f (d.relabel (stateCircles ec) (stateIntervals ea))

variable {W : MorphismProperty OpenClosedWord} {γ γ' α α' : Type}
  {d : SurfaceDatum.{0, 0, 0} γ α}

/-- Isomorphic data have the same states. -/
theorem HasStates.iso {e : SurfaceDatum.{0, 0, 0} γ α} (h : HasStates W d) (x : d.Iso e) :
    HasStates W e := fun m ec ea =>
  let ⟨f, hf, hd⟩ := h m ec ea
  ⟨f, hf, hd.iso (x.map _ _)⟩

/-- Renamed data have the same states. -/
theorem HasStates.relabel (h : HasStates W d) (ec : γ ≃ γ') (ea : α ≃ α') :
    HasStates W (d.relabel ec ea) := fun m ec' ea' =>
  let ⟨f, hf, hd⟩ := h m (ec.trans ec') (ea.trans ea')
  ⟨f, hf, hd.iso (SurfaceDatum.relabelTransIso d ec ea (stateCircles ec') (stateIntervals ea')).symm⟩

/-- A morphism after a state which permutes the letters renames the datum. -/
theorem HasData.comp_cylinder {l m n : OpenClosedWord} {f : l ⟶ m} {g : m ⟶ n}
    {d : SurfaceDatum.{0, 0, 0} (HomCircles l m) (HomIntervals l m)}
    {σ : Circles m.seq ≃ Circles n.seq} {τ : Intervals m.seq ≃ Intervals n.seq}
    (hf : HasData f d) (hg : HasData g (cylinderDatum σ τ)) :
    HasData (f ≫ g) (d.relabel ((Equiv.refl _).sumCongr σ) ((Equiv.refl _).sumCongr τ)) :=
  hf.comp hg (SurfaceDatum.isContraction_cylinderDatum d σ τ)

variable (hW : IsTensorClosed W)
include hW

/-- One state in the class gives all: the others differ by a permutation of the letters. -/
theorem hasStates_of_state {n : OpenClosedWord} {f : 𝟙_ OpenClosedWord ⟶ n}
    (ec₀ : γ ≃ Circles n.seq) (ea₀ : α ≃ Intervals n.seq) (hf : W f)
    (hd : HasData f (d.relabel (stateCircles ec₀) (stateIntervals ea₀))) : HasStates W d := by
  intro m ec ea
  have := hW.toIsMultiplicative
  obtain ⟨h, hh, -, hh'⟩ := exists_permutation W (fun v => W.id_mem v)
    (fun e => hW.eqToHom e) (fun hf hg => hW.tensor _ _ hf hg) hW.braiding
    (ec₀.symm.trans ec) (ea₀.symm.trans ea)
  refine ⟨f ≫ h, W.comp_mem _ _ hf hh, (hd.comp_cylinder hh').iso ?_⟩
  refine (SurfaceDatum.relabelTransIso d _ _ _ _).trans ?_
  rw [show (stateCircles ec₀).trans ((Equiv.refl _).sumCongr (ec₀.symm.trans ec)) =
      stateCircles ec from Equiv.ext fun c => by simp,
    show (stateIntervals ea₀).trans ((Equiv.refl _).sumCongr (ea₀.symm.trans ea)) =
      stateIntervals ea from Equiv.ext fun c => by simp]
  exact SurfaceDatum.Iso.refl _

/-- The empty datum is that of the identity. -/
theorem hasStates_emptyDatum : HasStates W SurfaceDatum.emptyDatum := by
  have := hW.toIsMultiplicative
  refine hasStates_of_state (n := 𝟙_ OpenClosedWord) (f := 𝟙 _) hW (Equiv.refl _) (Equiv.refl _)
    (W.id_mem _) ((hasData_id _).iso ?_)
  exact ⟨Equiv.sumEmpty Empty Empty, fun c => c.elim Empty.elim Empty.elim,
    fun a => a.elim Empty.elim Empty.elim, Equiv.ext fun a => a.elim Empty.elim Empty.elim,
    fun p => p.elim Empty.elim Empty.elim, fun p => p.elim Empty.elim Empty.elim⟩

/-- Data with states have states side by side. -/
theorem HasStates.union [Finite γ] [Finite α] [Finite γ'] [Finite α']
    {e : SurfaceDatum.{0, 0, 0} γ' α'} (hd : HasStates W d) (he : HasStates W e) :
    HasStates W (d.disjointUnion e) := by
  obtain ⟨m, ⟨ec⟩, ⟨ea⟩⟩ := exists_word γ α
  obtain ⟨m', ⟨ec'⟩, ⟨ea'⟩⟩ := exists_word γ' α'
  obtain ⟨f, hf, hfd⟩ := hd m ec ea
  obtain ⟨g, hg, hgd⟩ := he m' ec' ea'
  refine hasStates_of_state (n := m ⊗ m') (f := f ⊗ₘ g) hW
    ((ec.sumCongr ec').trans (Circles.append m.seq m'.seq).symm)
    ((ea.sumCongr ea').trans (Intervals.append m.seq m'.seq).symm) (hW.tensor _ _ hf hg)
    ((hfd.tensor hgd).iso ?_)
  exact
    { compEquiv := Equiv.refl _
      circ_eq := by
        rintro (c | c)
        · exact c.elim
        · obtain ⟨x | x, rfl⟩ := (Circles.append _ _).symm.surjective c <;>
            simp [SurfaceDatum.relabel, SurfaceDatum.disjointUnion] <;>
            refine Eq.symm ?_ <;>
            show Sum.map d.circ e.circ ((ec.sumCongr ec').symm
              (Circles.append m.seq m'.seq ((Circles.append m.seq m'.seq).symm _))) = _ <;>
            rw [Equiv.apply_symm_apply] <;> rfl
      intv_eq := by
        rintro (a | a)
        · exact a.elim
        · obtain ⟨x | x, rfl⟩ := (Intervals.append _ _).symm.surjective a <;>
            simp [SurfaceDatum.relabel, SurfaceDatum.disjointUnion] <;>
            refine Eq.symm ?_ <;>
            show Sum.map d.intv e.intv ((ea.sumCongr ea').symm
              (Intervals.append m.seq m'.seq ((Intervals.append m.seq m'.seq).symm _))) = _ <;>
            rw [Equiv.apply_symm_apply] <;> rfl
      succ_eq := Equiv.ext <| by
        rintro (a | a)
        · exact a.elim
        · obtain ⟨x | x, rfl⟩ := (Intervals.append _ _).symm.surjective a <;>
            simp [SurfaceDatum.relabel, SurfaceDatum.disjointUnion, Equiv.permCongr_apply] <;>
            refine Eq.symm ?_ <;>
            show stateIntervals _ (Sum.map d.succ e.succ ((ea.sumCongr ea').symm
              (Intervals.append m.seq m'.seq ((Intervals.append m.seq m'.seq).symm _)))) = _ <;>
            rw [Equiv.apply_symm_apply] <;> rfl
      windows_eq := fun _ => rfl
      genus_eq := fun _ => rfl }

/-- **Gluing along a wiring.**  If `p : P ⟶ 𝟙` in the class consists of annuli and strips, and
`e` arises from `d` by gluing the pieces named by `P` in the pairs of `p`, then the states of
`d` followed by `p` are states of `e`. -/
theorem HasStates.cap [Finite α] [Finite α'] {e : SurfaceDatum.{0, 0, 0} γ' α'}
    (hd : HasStates W d) {P : OpenClosedWord} {p : P ⟶ 𝟙_ OpenClosedWord}
    {w : SurfaceDatum.{0, 0, 0} (HomCircles P (𝟙_ _)) (HomIntervals P (𝟙_ _))}
    {u : Perm (HomCircles P (𝟙_ _))} (hp : W p) (hpd : HasData p w) (hw : w.IsWiring u)
    {gc : Perm γ} {ga : Perm α} {ic : γ' → γ} {ia : α' → α}
    (h : d.IsContraction e gc ga ic ia) (kc : γ ≃ Circles P.seq ⊕ γ')
    (ka : α ≃ Intervals P.seq ⊕ α') (hkc : ∀ x, kc (ic x) = Sum.inr x)
    (hka : ∀ x, ka (ia x) = Sum.inr x)
    (hgc : ∀ b b', u (Sum.inl b) = Sum.inl b' → gc (kc.symm (Sum.inl b)) = kc.symm (Sum.inl b'))
    (hga : ∀ b b', w.succ (Sum.inl b) = Sum.inl b' →
      ga (ka.symm (Sum.inl b)) = ka.symm (Sum.inl b')) :
    HasStates W e := by
  intro m ec ea
  have := hW.toIsMultiplicative
  let kc' : γ ≃ Circles (P ⊗ m).seq :=
    kc.trans (((Equiv.refl _).sumCongr ec).trans (Circles.append P.seq m.seq).symm)
  let ka' : α ≃ Intervals (P ⊗ m).seq :=
    ka.trans (((Equiv.refl _).sumCongr ea).trans (Intervals.append P.seq m.seq).symm)
  obtain ⟨f, hf, hfd⟩ := hd (P ⊗ m) kc' ka'
  refine ⟨f ≫ (p ⊗ₘ 𝟙 m), W.comp_mem _ _ hf (hW.tensor _ _ hp (W.id_mem m)),
    hfd.comp (hpd.tensor (hasData_id m)) ?_⟩
  have hu := (hw.disjointUnion (SurfaceDatum.isWiring_cylinderDatum
    (Equiv.refl (Circles m.seq)) (Equiv.refl (Intervals m.seq)))).relabel
      ((Equiv.sumSumSumComm _ _ _ _).trans ((Circles.append P.seq m.seq).symm.sumCongr
        (Circles.append (𝟙_ OpenClosedWord).seq m.seq).symm))
      ((Equiv.sumSumSumComm _ _ _ _).trans ((Intervals.append P.seq m.seq).symm.sumCongr
        (Intervals.append (𝟙_ OpenClosedWord).seq m.seq).symm))
  refine SurfaceDatum.IsContraction.of_wiring (gc := (stateCircles kc').permCongr gc)
    (ga := (stateIntervals ka').permCongr ga)
    (bc := fun c : Circles m.seq => (Circles.append P.seq m.seq).symm (Sum.inr c))
    (ba := fun c : Intervals m.seq => (Intervals.append P.seq m.seq).symm (Sum.inr c))
    hu (fun c => ?_) (fun c => ?_) (fun b b' hb => ?_) (fun b b' hb => ?_) ?_
  · show ((Equiv.sumSumSumComm _ _ _ _).trans _).permCongr _ _ = _
    rw [Equiv.permCongr_apply]
    simp
    rfl
  · show ((Equiv.sumSumSumComm _ _ _ _).trans _).permCongr _ _ = _
    rw [Equiv.permCongr_apply]
    simp [SurfaceDatum.disjointUnion, cylinderDatum]
    rfl
  · obtain ⟨x | x, rfl⟩ := (Circles.append P.seq m.seq).symm.surjective b
    · rcases hx : u (Sum.inl x) with x' | x'
      · simp [hx] at hb
        subst hb
        simp [kc', hgc x x' hx]
      · exact x'.elim
    · simp at hb
  · obtain ⟨x | x, rfl⟩ := (Intervals.append P.seq m.seq).symm.surjective b
    · rcases hx : w.succ (Sum.inl x) with x' | x'
      · simp [SurfaceDatum.relabel, SurfaceDatum.disjointUnion, hx] at hb
        subst hb
        simp [ka', hga x x' hx]
      · exact x'.elim
    · simp [SurfaceDatum.relabel, SurfaceDatum.disjointUnion, cylinderDatum] at hb
  · have hK := (h.of_relabel (SurfaceDatum.Iso.refl
      (d.relabel (stateCircles kc') (stateIntervals ka')))).relabel_result
      (stateCircles ec) (stateIntervals ea)
    convert! hK using 1
    · funext x
      rcases x with x | x
      · exact x.elim
      · simp [kc', hkc]
    · funext x
      rcases x with x | x
      · exact x.elim
      · simp [ka', hka]

end OpenClosedWord
