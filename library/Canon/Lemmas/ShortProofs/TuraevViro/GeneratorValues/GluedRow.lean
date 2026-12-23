/-
The rows of tree values of glued bands.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.StarRows
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeReorient
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeValueOrder
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TubeSigns

/-!
# Glued bands in a row

The paths of a band of glued parts come part by part, with the edges of the tubes as paths of
their own and with the signs of the parts.  The circles may be moved to the front and the signs
taken along the arcs of the rim, with the same tree value, so its row is that of any tree value
on the rim with longer arcs.

## Main results

* `IsBandTreeValue.circles_first`: **the circles first, with the signs of the rim.**
* `IsBandTreeValue.glued_row`: **one row.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] {Rm κ : Type t} [Finite Rm] [Fintype κ]
  {r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out}} {w : k}
  {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm} {T TG : TreeShape}
  {arcs segs Ps : List (List Rm)} {cs cs' : List κ} {sgn : Rm → Bool} {σ p : Rm → Rm}
  {d : Rm → κ}
  {Φ : (∀ lam q, 𝟙_ C ⟶ S.rootObj lam q) →
    (∀ lam i, (𝟙_ C ⟶ S.discObj lam i) →ₗ[k] k) → k}
  {B : Center C} {G : 𝟙_ C ⟶ B.1}

open Classical in
/-- **The circles first, with the signs of the rim.** -/
theorem IsBandTreeValue.circles_first [Nonempty κ]
    (hrim : IsSubdividedRim S pair b₀ T arcs cs segs) (hPs : Ps.Perm (rimPaths S arcs cs))
    (hS : IsTreePathShape { S with sign := sgn } pair (pathSides Ps) b₀ TG σ p d)
    (hsgn : ∀ a ∈ pathSides Ps, sgn a = false) (hcs : cs'.Perm cs)
    (hG : IsBandTreeValue k r w S pair b₀ sgn (pathSides Ps) TG Φ B G) :
    ∃ a : List Rm, (∀ b ∈ a, pair (S.next b) ≠ S.next b) ∧
      IsTreePathShape { S with sign := rimSign pair arcs } pair
        (pathSides (cs'.map fun c => (S.side c).reverse) ++ a) b₀ TG σ p d ∧
      IsBandTreeValue k r w S pair b₀ (rimSign pair arcs)
        (pathSides (cs'.map fun c => (S.side c).reverse) ++ a) TG Φ B G := by
  obtain ⟨σ₀, p₀, d₀, hS₀, -, -⟩ := hrim.exists_treePathShape_forall_perm
  have hperm : ∀ {Qs : List (List Rm)}, Qs.Perm (rimPaths S arcs cs) →
      (pathSides Qs).Perm (pathSides Ps) := fun hQ => ((hQ.trans hPs.symm).map _).flatten
  have hS' := hS.congr_sign (sgn' := rimSign pair arcs) (hS₀ Ps hPs).sign_eq
  have hshape : ∀ {Qs : List (List Rm)}, Qs.Perm (rimPaths S arcs cs) →
      IsTreePathShape { S with sign := rimSign pair arcs } pair (pathSides Qs) b₀ TG σ p d :=
    fun hQ => hS'.reorder (hperm hQ) fun u a v e a' ha' hn => by
      rcases (hS₀ _ hQ).path u a v e with ⟨a'', ha'', hn'⟩ | ⟨hne, -⟩
      · exact (S.next.injective (hn'.trans hn.symm)) ▸ ha''
      · exact absurd hn (hne a' ((hperm hQ).mem_iff.2 ha'))
  have hrs : ∀ a ∈ pathSides Ps, rimSign pair arcs a = sgn a := fun a ha =>
    (hrim.rimSign_eq_false (fun A hA => hPs.mem_iff.1 hA) ha).trans (hsgn a ha).symm
  have hval : IsBandTreeValue k r w S pair b₀ (rimSign pair arcs) (pathSides Ps) TG Φ B G :=
    hG.congr_sign (fun _ hb => hrim.rimSign_pair hb) fun a ha =>
      ⟨hrs a ha, ((hS₀ Ps hPs).sign_eq a ha).trans ((hrs a ha).trans (hS.sign_eq a ha).symm)⟩
  suffices key : ∀ L : List (List Rm), L.Nodup →
      (∀ A ∈ L, A ∈ cs.map fun c => (S.side c).reverse) →
      ∃ R, (L ++ R).Perm (rimPaths S arcs cs) ∧
        IsBandTreeValue k r w S pair b₀ (rimSign pair arcs) (pathSides (L ++ R)) TG Φ B G by
    obtain ⟨R, hR, hv⟩ := key (cs'.map fun c => (S.side c).reverse)
      ((hcs.map _).nodup_iff.2 (List.nodup_append.1 hrim.nodup_paths).2.1)
      fun A hA => (hcs.map _).mem_iff.1 hA
    refine ⟨pathSides R, fun b hb => ?_, ?_, ?_⟩
    · have hR' : R.Perm arcs := by
        refine (List.perm_append_left_iff _).1
          ((((hcs.map _).append_right R).symm.trans hR).trans List.perm_append_comm)
      obtain ⟨L, hL, hbL⟩ := List.mem_flatten.1 hb
      obtain ⟨A, hA, rfl⟩ := List.mem_map.1 hL
      exact (hrim.pair_ne_of_mem_tail (hR'.mem_iff.1 hA) (List.mem_reverse.1 hbL)).1
    · simpa only [pathSides, List.map_append, List.flatten_append] using hshape hR
    · simpa only [pathSides, List.map_append, List.flatten_append] using hv
  intro L hL hmem
  induction L with
  | nil => exact ⟨Ps, by simpa using hPs, by simpa using hval⟩
  | cons A L ih =>
    obtain ⟨hAL, hL'⟩ := List.nodup_cons.1 hL
    obtain ⟨R, hR, hv⟩ := ih hL' fun A' h' => hmem A' (List.mem_cons_of_mem _ h')
    have hA : A ∈ rimPaths S arcs cs := List.mem_append_right _ (hmem A List.mem_cons_self)
    obtain ⟨U, V, rfl⟩ := List.append_of_mem
      ((List.mem_append.1 (hR.mem_iff.2 hA)).resolve_left hAL)
    have hQ : ((A :: L) ++ (U ++ V)).Perm (rimPaths S arcs cs) := by
      refine List.Perm.trans ?_ hR
      rw [← List.append_assoc L, List.cons_append, ← List.append_assoc]
      exact (List.perm_middle).symm
    refine ⟨U ++ V, hQ, ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (hmem A List.mem_cons_self)
    have hsides : pathSides ((S.side c).reverse :: L ++ (U ++ V)) =
        (S.side c).reverse.tail.reverse ++ pathSides (L ++ U) ++ pathSides V := by
      simp [pathSides, List.map_append, List.flatten_append]
    rw [hsides]
    refine IsBandTreeValue.move_front ?_ (hsides ▸ hshape hQ) (fun x hx => ?_) fun x hx u hu => ?_
    · simpa [pathSides, List.map_append, List.flatten_append] using hv
    · exact hrim.pair_eq_of_mem_tail hc (List.mem_reverse.1 hx)
    · obtain ⟨M, hM, hxM⟩ := List.mem_flatten.1 hu
      obtain ⟨A', hA', rfl⟩ := List.mem_map.1 hM
      have hA'' : A' ∈ rimPaths S arcs cs := hR.mem_iff.1 (by
        rcases List.mem_append.1 hA' with h | h
        exacts [List.mem_append_left _ h, List.mem_append_right _ (List.mem_append_left _ h)])
      have hne : A' ≠ (S.side c).reverse := by
        rintro rfl
        have hn := hQ.nodup_iff.2 ?_
        · rw [List.cons_append, List.nodup_cons, ← List.append_assoc] at hn
          exact hn.1 (List.mem_append_left _ hA')
        · exact hrim.nodup_paths
      obtain ⟨y, z, ez⟩ : ∃ y z, A' = y ++ S.next u :: u :: z := by
        obtain ⟨y, b, z, e⟩ := exists_eq_append_of_mem_tail (List.mem_reverse.1 hxM)
        exact ⟨y, z, by rwa [hrim.next_eq (hrim.mem_segs.1 A' hA'') e]⟩
      obtain ⟨y', z', ez'⟩ : ∃ y z, (S.side c).reverse = y ++ S.next x :: x :: z := by
        obtain ⟨y, b, z, e⟩ := exists_eq_append_of_mem_tail (List.mem_reverse.1 hx)
        exact ⟨y, z, by rwa [hrim.next_eq (hrim.mem_segs.1 _ hA) e]⟩
      have hdis : ∀ q, q ∈ A' → q ∉ (S.side c).reverse := fun q hq hq' =>
        hne (hrim.eq_of_mem hA'' hA hq hq')
      exact ⟨fun e => hdis u (by simp [ez]) (e ▸ by simp [ez']),
        fun e => hdis (S.next u) (by simp [ez]) (e ▸ by simp [ez']),
        fun e => hdis u (by simp [ez]) (e ▸ by simp [ez'])⟩

open Classical in
/-- **One row.**  A tree value for the paths of glued parts and one on a rim whose arcs have the
same sides agree in the row of the leaves. -/
theorem IsBandTreeValue.glued_row [IsSpherical C] [Nonempty κ]
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i) (hw : w ≠ 0)
    (hrim : IsSubdividedRim S pair b₀ T arcs cs segs) (hPs : Ps.Perm (rimPaths S arcs cs))
    (hS : IsTreePathShape { S with sign := sgn } pair (pathSides Ps) b₀ TG σ p d)
    (hsgn : ∀ a ∈ pathSides Ps, sgn a = false) (hcs : cs'.Perm cs)
    {arcs' : List (List Rm)} (harcs : ∀ b, b ∈ arcs'.flatten ↔ b ∈ arcs.flatten) {a' : List Rm}
    (ha' : ∀ b ∈ a', pair (S.next b) ≠ S.next b) (hne : a' ≠ []) {T' : TreeShape}
    {σ' p' : Rm → Rm} {d' : Rm → κ}
    (hS' : IsTreePathShape { S with sign := rimSign pair arcs' } pair
      (pathSides (cs'.map fun c => (S.side c).reverse) ++ a') b₀ T' σ' p' d') :
    let z := fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d b))
    let z' := fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d' b))
    ∀ (g : 𝟙_ C ⟶ (TG.block σ z b₀).1) (f : 𝟙_ C ⟶ (T'.block σ' z' b₀).1),
    IsBandTreeValue k r w S pair b₀ sgn (pathSides Ps) TG Φ (TG.block σ z b₀) g →
    IsBandTreeValue k r w S pair b₀ (rimSign pair arcs')
      (pathSides (cs'.map fun c => (S.side c).reverse) ++ a') T' Φ (T'.block σ' z' b₀) f →
    ∃ e : (TG.leaves σ b₀).map z = (T'.leaves σ' b₀).map z',
      g ≫ ((TreeShape.flatIso σ z TG b₀).hom ≫ eqToHom (congrArg (listObj id) e)).f =
        f ≫ (TreeShape.flatIso σ' z' T' b₀).hom.f := by
  intro z z' g f hg hf
  rw [rimSign_congr pair harcs] at hS' hf
  obtain ⟨a, ha, hSa, hga⟩ := hg.circles_first hrim hPs hS hsgn hcs
  exact IsBandTreeValue.flat_eq hdim hr hw
    (fun b hb => (List.mem_append.1 hb).elim (ha b) (ha' b)) hne rfl rfl hSa hS' g f hga hf

end ShortProofs.TuraevViroExtended

end
