import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Sl2
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.GrassmannianModel.Relations
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.Powers
import Mathlib.Data.Fintype.Card
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Divided powers of the categorified quantum group of `sl₂` are torsion-free

Over a ring that embeds in a field, an idempotent of divided powers does not act by zero in the
Grassmannian model whenever the labellings exist: otherwise the nilHecke relations would make the
identity act by zero. Hence, over a domain, with fractions of polynomials as parameters, no nonzero
multiple of the identity of a composite of two divided powers vanishes.

## Main statements

* `Canon.CategorifiedQuantumGroup.eq_zero_of_smul_id_divEF`
* `Canon.CategorifiedQuantumGroup.eq_zero_of_smul_id_divFE`
-/

noncomputable section

open CategoryTheory

namespace Canon

namespace NilHeckeRelations

variable {A B : Type*} [Ring A] [Semiring B] {t x : ℕ → A}

/-- A homomorphism that kills the nilHecke idempotent kills one. -/
lemma one_eq_zero_of_map_nilHeckeIdempotent : ∀ {n : ℕ}, NilHeckeRelations n t x →
    ∀ φ : A →+* B, φ (nilHeckeIdempotent t x n) = 0 → (1 : B) = 0
  | 0, _, φ, h => by simpa [nilHeckeIdempotent, longestWord, staircase] using h
  | n + 1, H, φ, h => by
    refine one_eq_zero_of_map_nilHeckeIdempotent (H.mono n.le_succ) φ ?_
    rw [← H.sum_splitLeft_mul_splitRight, map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← H.splitLeft_mul_nilHeckeIdempotent r, map_mul, map_mul, h, mul_zero, zero_mul]

end NilHeckeRelations

namespace TwoPresentation.ShiftedPath

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation.{w} k L X Γ} {lam mu nu : X}

/-- A multiple of a horizontal composite of endomorphisms vanishes only when that multiple of the
juxtaposed diagrams lies in the relations. -/
lemma smul_mem_relations_of_hcompHom_eq_zero {F : S.ShiftedPath mu nu}
    {G : S.ShiftedPath lam mu} (a b : S.quiver.DiagramAlgebra k)
    (ha : a ∈ S.quiver.homogeneousDiagrams k mu F.path F.path (F.shift - F.shift))
    (hb : b ∈ S.quiver.homogeneousDiagrams k lam G.path G.path (G.shift - G.shift)) {c : k}
    (h : c • hcompHom (homMk a ha) (homMk b hb) = 0) :
    c • (S.quiver.whisker k [] G.path a * S.quiver.whisker k F.path [] b) ∈
      S.relations lam (F.path ++ G.path) (F.path ++ G.path) := by
  have h₀ : hcompHom (homMk a ha) (homMk b hb) = (Submodule.Quotient.mk
      ⟨_, horizontal_mem G.weight_eq (by simp [ShiftedPath.hcomp]) ha hb⟩ :
        F.hcomp G ⟶ F.hcomp G) :=
    horizontal_mk G.weight_eq _ ⟨a, ha⟩ ⟨b, hb⟩
  rw [h₀] at h
  have h₁ := ((S.homogeneousRelations lam (F.path ++ G.path) (F.path ++ G.path)
    ((F.hcomp G).shift - (F.hcomp G).shift)).mkQ.map_smul c _).trans h
  have h₂ := Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 h₁)
  exact h₂

end TwoPresentation.ShiftedPath

namespace TwoPresentation.Completion

universe w

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]
  {S : TwoPresentation.{w} k L X Γ} {lam mu : X}

/-- A multiple of the identity of a composite vanishes entry by entry. -/
lemma smul_hcompHom_eq_zero {nu : X} {Y : Completion S mu nu} {Z : Completion S lam mu} {c : k}
    (h : c • 𝟙 (hcomp Y Z) = 0) (i : Y.X.ι) (j : Z.X.ι) :
    c • ShiftedPath.hcompHom (Y.p i i) (Z.p j j) = 0 :=
  congrArg (fun g : hcomp Y Z ⟶ hcomp Y Z => g.f (i, j) (i, j)) h

end TwoPresentation.Completion

namespace CategorifiedQuantumGroup

open TwoPresentation
open GradedTwoQuiver hiding degree source target

section summands

variable {I X k : Type*} [AddCommGroup X] [CommRing k] {D : CartanDatum I} {R : RootDatum D X}
  {P : KLRParameters D k} {lam nu mu : X} {v w : SignedSequence I}

/-- A multiple of the identity of a composite of two summands vanishes only when that multiple of
their juxtaposed idempotents lies in the relations. -/
lemma smul_mem_relations_of_smul_id_hcomp (h : lam + R.seqWeight v = nu)
    (h' : nu + R.seqWeight w = mu) (t t' : ℤ) {a b : (quiver R).DiagramAlgebra k}
    (ha : a ∈ (quiver R).homogeneousDiagrams k nu w w 0)
    (hi : (presentation R P).Congr nu w w (a * a) a)
    (hb : b ∈ (quiver R).homogeneousDiagrams k lam v v 0)
    (hj : (presentation R P).Congr lam v v (b * b) b) {c : k}
    (hc : c • 𝟙 (Completion.hcomp (summand h' t a ha hi) (summand h t' b hb hj)) = 0) :
    c • ((quiver R).whisker k [] v a * (quiver R).whisker k w [] b) ∈
      (presentation R P).relations lam (w ++ v) (w ++ v) :=
  ShiftedPath.smul_mem_relations_of_hcompHom_eq_zero (S := presentation R P)
    (F := ⟨w, h', t⟩) (G := ⟨v, h, t'⟩) a b (by simpa using ha) (by simpa using hb)
    (Completion.smul_hcompHom_eq_zero hc ⟨⟩ ⟨⟩)

/-- The composite of two divided powers cuts out their juxtaposed idempotents. -/
lemma smul_mem_relations_of_smul_id_dividedPower {s s' : SignedIndex I} {a b : ℕ}
    (h' : lam + R.seqWeight (List.replicate b s') = nu)
    (h : nu + R.seqWeight (List.replicate a s) = mu) {c : k}
    (hc : c • 𝟙 (Completion.hcomp (dividedPower R P s a h) (dividedPower R P s' b h')) = 0) :
    c • ((quiver R).whisker k [] (List.replicate b s') (dividedIdempotentDiagram k R s a) *
        (quiver R).whisker k (List.replicate a s) [] (dividedIdempotentDiagram k R s' b)) ∈
      (presentation R P).relations lam (List.replicate a s ++ List.replicate b s')
        (List.replicate a s ++ List.replicate b s') :=
  smul_mem_relations_of_smul_id_hcomp h' h (-((D.d s.index : ℤ) * a.choose 2))
    (-((D.d s'.index : ℤ) * b.choose 2)) (dividedIdempotentDiagram_mem R nu s a)
    (isIdempotent_dividedIdempotentDiagram R P nu s a) (dividedIdempotentDiagram_mem R lam s' b)
    (isIdempotent_dividedIdempotentDiagram R P lam s' b) hc

end summands

namespace GrassmannianModel

variable {N : ℕ} {K : Type*} [Field K] {x : Fin N → K} {k : Type*} [CommRing k] [Algebra k K]
  {S : Finset (Fin N)} (P : KLRParameters (CartanDatum.typeA 1) k) (hx : Function.Injective x)

variable (x S) in
/-- The action of endomorphisms of a sequence on the combinations of its labellings. -/
def endHom (w : SignedSequence (Fin 1)) :
    (presentation sl2RootDatum P).endDiagrams w →+*
      (Module.End K (space (K := K) S w))ᵐᵒᵖ where
  toFun a := MulOpposite.op ((act x S (a : (quiver sl2RootDatum).DiagramAlgebra k)).restrict
    fun _ hf => act_mem x a.2 hf)
  map_one' := MulOpposite.unop_injective <| LinearMap.ext fun f => Subtype.ext <| by simp
  map_mul' a b := MulOpposite.unop_injective <| LinearMap.ext fun f => Subtype.ext <| by
    simp [act_mul]
  map_zero' := MulOpposite.unop_injective <| LinearMap.ext fun f => Subtype.ext <| by simp
  map_add' a b := MulOpposite.unop_injective <| LinearMap.ext fun f => Subtype.ext <| by
    simp [act_add]

variable (S) in
/-- The action of the classes of endomorphisms at the weight of `S`. -/
def endRingHom (w : SignedSequence (Fin 1)) :
    (presentation sl2RootDatum P).EndRing (weight S) w →+*
      (Module.End K (space (K := K) S w))ᵐᵒᵖ :=
  have : ((presentation sl2RootDatum P).endRelations (weight S) w).IsTwoSided :=
    ⟨fun b ha => mul_mem_relations_right ha b.2⟩
  Ideal.Quotient.lift ((presentation sl2RootDatum P).endRelations (weight S) w) (endHom x S P w)
    fun _ ha => MulOpposite.unop_injective <| LinearMap.ext fun f => Subtype.ext <|
      act_relations hx ha f.2

include P hx

/-- The idempotent of a divided power acts nontrivially once a labelling exists. -/
lemma exists_act_dividedIdempotentDiagram_ne_zero (s : SignedIndex (Fin 1)) {m : ℕ}
    {q : List (Fin N)}
    (hq : IsState S (List.replicate m s) q) :
    ∃ c, IsState S (List.replicate m s) c ∧
      act x S (dividedIdempotentDiagram k sl2RootDatum s m) (Finsupp.single c 1) ≠ 0 := by
  by_contra! hzero
  set w := List.replicate m s with hw
  let τ : ℕ → (presentation sl2RootDatum P).endDiagrams w :=
    fun a => ⟨_, strandCrossing_mem s m a⟩
  let y : ℕ → (presentation sl2RootDatum P).endDiagrams w :=
    fun a => ⟨_, strandDot_mem s m a⟩
  have h : (1 : (Module.End K (space (K := K) S w))ᵐᵒᵖ) = 0 :=
    (nilHeckeRelations sl2RootDatum P (weight S) s m).one_eq_zero_of_map_nilHeckeIdempotent
    (endRingHom S P hx w) ?_
  · have := congrArg (fun g : (Module.End K (space (K := K) S w))ᵐᵒᵖ =>
      ((MulOpposite.unop g ⟨_, single_mem_space hq (1 : K)⟩ :
      space (K := K) S w) : List (Fin N) →₀ K)) h
    simp at this
  · rw [← map_nilHeckeIdempotent ((presentation sl2RootDatum P).toEndRing (weight S) w) τ y]
    refine MulOpposite.unop_injective <| LinearMap.ext fun f => Subtype.ext ?_
    show act x S (((presentation sl2RootDatum P).endDiagrams w).val.toRingHom
      (nilHeckeIdempotent τ y m)) f.1 = 0
    rw [map_nilHeckeIdempotent]
    exact eq_on_space (ψ := (0 : Module.End K (List (Fin N) →₀ K))) hzero f.2

/-- The juxtaposition of the idempotents of two divided powers acts nontrivially once labellings
exist. -/
lemma exists_act_juxtapose_ne_zero (s s' : SignedIndex (Fin 1)) {a b : ℕ} {q : List (Fin N)}
    (hq : IsState S (List.replicate b s') q)
    (hp : ∀ c, IsState S (List.replicate b s') c →
      ∃ p, IsState (region S (List.replicate b s') c) (List.replicate a s) p) :
    ∃ c, IsState S (List.replicate a s ++ List.replicate b s') c ∧
      act x S ((quiver sl2RootDatum).whisker k [] (List.replicate b s')
          (dividedIdempotentDiagram k sl2RootDatum s a) *
        (quiver sl2RootDatum).whisker k (List.replicate a s) []
          (dividedIdempotentDiagram k sl2RootDatum s' b)) (Finsupp.single c 1) ≠ 0 := by
  obtain ⟨q, hq, hB⟩ := exists_act_dividedIdempotentDiagram_ne_zero P hx s' hq
  obtain ⟨p, hp⟩ := hp q hq
  obtain ⟨p, hp, hA⟩ := exists_act_dividedIdempotentDiagram_ne_zero P hx s hp
  refine ⟨p ++ q, (isState_append _ _ hp.length_eq).2 ⟨hq, hp⟩, ?_⟩
  set T := region S (List.replicate b s') q with hT
  have hAd : dividedIdempotentDiagram k sl2RootDatum s a ∈
      (quiver sl2RootDatum).diagrams k (List.replicate a s) (List.replicate a s) :=
    homogeneousDiagrams_le _ _ _ _ (dividedIdempotentDiagram_mem sl2RootDatum (0 : ℤ) s a)
  have hBd : dividedIdempotentDiagram k sl2RootDatum s' b ∈
      (quiver sl2RootDatum).diagrams k (List.replicate b s') (List.replicate b s') :=
    homogeneousDiagrams_le _ _ _ _ (dividedIdempotentDiagram_mem sl2RootDatum (0 : ℤ) s' b)
  set g := act x T (dividedIdempotentDiagram k sl2RootDatum s a) (Finsupp.single p 1) with hg
  set g' := act x S (dividedIdempotentDiagram k sl2RootDatum s' b) (Finsupp.single q 1) with hg'
  have hgs : g ∈ space T (List.replicate a s) := act_mem x hAd (single_mem_space hp 1)
  have e₁ : act x S ((quiver sl2RootDatum).whisker k [] (List.replicate b s')
      (dividedIdempotentDiagram k sl2RootDatum s a)) (Finsupp.single (p ++ q) 1) =
        place [] q g := by
    have := act_whisker x (u := []) (v := List.replicate b s') hAd (p := []) (q := q) rfl
      (single_mem_space hp (1 : K))
    simpa [place_single] using this
  rw [act_mul, e₁]
  intro h0
  obtain ⟨p', hp'⟩ := Finsupp.ne_iff.1 hA
  obtain ⟨q', hq'⟩ := Finsupp.ne_iff.1 hB
  have key : act x S ((quiver sl2RootDatum).whisker k (List.replicate a s) []
      (dividedIdempotentDiagram k sl2RootDatum s' b)) (place [] q g) =
        g.sum fun c e => e • place c [] g' := by
    conv_lhs => rw [← Finsupp.sum_single g]
    rw [map_finsuppSum, map_finsuppSum]
    refine Finsupp.sum_congr fun c hc => ?_
    have hcl : c.length = (List.replicate a s).length :=
      (IsState.length_eq (((Finsupp.mem_supported K g).1 hgs) hc))
    have := act_whisker x (u := List.replicate a s) (v := []) hBd (p := c) (q := []) hcl
      (single_mem_space (S := region S [] []) hq (1 : K))
    rw [place_single, List.nil_append, ← Finsupp.smul_single_one (c ++ q), map_smul]
    congr 1
    simpa [place_single, hg', region] using this
  rw [key] at h0
  have hcl : ∀ c ∈ g.support, c.length = p'.length := fun c hc =>
    (IsState.length_eq ((Finsupp.mem_supported K g).1 hgs hc)).trans
      (IsState.length_eq
        ((Finsupp.mem_supported K g).1 hgs (Finsupp.mem_support_iff.2 hp'))).symm
  have hne : ∀ c ∈ g.support, c ≠ p' → (place c [] g') (p' ++ q') = 0 := fun c hc hne => by
    rw [place, Finsupp.lmapDomain_apply, Finsupp.mapDomain_of_notMem_range]
    rintro ⟨d, hd⟩
    exact hne (List.append_inj_left (by simpa using hd) (hcl c hc))
  have hat : (place p' [] g') (p' ++ q') = g' q' := by
    rw [place, Finsupp.lmapDomain_apply]
    simp only [List.append_nil]
    exact Finsupp.mapDomain_apply (List.append_right_injective p') g' q'
  have := DFunLike.congr_fun h0 (p' ++ q')
  rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single p'
      (fun c hc h => by rw [Finsupp.smul_apply, hne c hc h, smul_zero])
      (fun h => by simp [Finsupp.notMem_support_iff.1 h]),
    Finsupp.smul_apply, hat, Finsupp.zero_apply] at this
  exact (smul_eq_zero.1 this).elim hp' hq'

/-- A coefficient whose multiple of the juxtaposed idempotents vanishes has zero image in the
field. -/
lemma algebraMap_eq_zero_of_smul_mem_relations (s s' : SignedIndex (Fin 1)) {a b : ℕ}
    {q : List (Fin N)} (hq : IsState S (List.replicate b s') q)
    (hp : ∀ c, IsState S (List.replicate b s') c →
      ∃ p, IsState (region S (List.replicate b s') c) (List.replicate a s) p)
    {c : k} (hc : c • ((quiver sl2RootDatum).whisker k [] (List.replicate b s')
          (dividedIdempotentDiagram k sl2RootDatum s a) *
        (quiver sl2RootDatum).whisker k (List.replicate a s) []
          (dividedIdempotentDiagram k sl2RootDatum s' b)) ∈
      (presentation sl2RootDatum P).relations (weight S)
        (List.replicate a s ++ List.replicate b s') (List.replicate a s ++ List.replicate b s')) :
    algebraMap k K c = 0 := by
  obtain ⟨r, hr, hne⟩ := exists_act_juxtapose_ne_zero P hx s s' hq hp
  have h := act_relations hx hc (single_mem_space hr (1 : K))
  rw [act_smul, LinearMap.smul_apply, ← algebraMap_smul K c] at h
  exact (smul_eq_zero.1 h).resolve_right hne

omit P hx

/-- Labellings of parallel strands exist when enough elements are on the side they move. -/
lemma exists_isState_replicate (s : SignedIndex (Fin 1)) : ∀ {m : ℕ} (T : Finset (Fin N)),
    (∀ i, s = .pos i → T.card + m ≤ N) → (∀ i, s = .neg i → m ≤ T.card) →
    ∃ c, IsState T (List.replicate m s) c ∧
      (∀ i, s = .pos i → (region T (List.replicate m s) c).card = T.card + m) ∧
      (∀ i, s = .neg i → (region T (List.replicate m s) c).card + m = T.card)
  | 0, T, _, _ => ⟨[], trivial, by simp [region], by simp [region]⟩
  | m + 1, T, hpos, hneg => by
    obtain ⟨c, hc, hc₁, hc₂⟩ := exists_isState_replicate s (m := m) T
      (fun i h => by have := hpos i h; omega) (fun i h => by have := hneg i h; omega)
    set U := region T (List.replicate m s) c with hU
    rcases s with i | i
    · have := hc₁ i rfl
      have := hpos i rfl
      obtain ⟨e, -, he⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := U) (t := Finset.univ) (by simp; omega)
      exact ⟨e :: c, ⟨hc, he⟩, fun _ _ => by
        simp only [List.replicate_succ, region, step]
        rw [← hU, Finset.card_insert_of_notMem he]; omega, nofun⟩
    · have := hc₂ i rfl
      have := hneg i rfl
      obtain ⟨e, he⟩ := Finset.card_pos.1 (show 0 < U.card by omega)
      exact ⟨e :: c, ⟨hc, he⟩, nofun, fun _ _ => by
        simp only [List.replicate_succ, region, step]
        rw [← hU, Finset.card_erase_of_mem he]; omega⟩

end GrassmannianModel

open GrassmannianModel

variable {k : Type*} [CommRing k] [IsDomain k] {P : KLRParameters (CartanDatum.typeA 1) k}
  {n mu : ℤ} {a b : ℕ}

/-- A coefficient killing the composite of two divided powers is zero, given labellings in a large
enough model. -/
private lemma eq_zero_of_smul_id_hcomp {s s' : SignedIndex (Fin 1)} {nu : ℤ}
    (h' : n + sl2RootDatum.seqWeight (List.replicate b s') = nu)
    (h : nu + sl2RootDatum.seqWeight (List.replicate a s) = mu) {c : k}
    (hc : c • 𝟙 (Completion.hcomp (dividedPower sl2RootDatum P s a h)
      (dividedPower sl2RootDatum P s' b h')) = 0) {M N : ℕ} (hn : 2 * (M : ℤ) - N = n)
    (hMN : M ≤ N) (hpos' : ∀ i, s' = .pos i → M + b ≤ N)
    (hneg' : ∀ i, s' = .neg i → b ≤ M)
    (hp : ∀ T : ℕ, T ≤ M + b → M ≤ T + b →
      (∀ i, s = .pos i → T + a ≤ N) ∧ (∀ i, s = .neg i → a ≤ T)) : c = 0 := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (n := M)
    (s := (Finset.univ : Finset (Fin N))) (by simpa using hMN)
  subst hS
  obtain ⟨q, hq, -, -⟩ := exists_isState_replicate (N := N) s' (m := b) S hpos' hneg'
  have hrel : c • ((quiver sl2RootDatum).whisker k [] (List.replicate b s')
          (dividedIdempotentDiagram k sl2RootDatum s a) *
        (quiver sl2RootDatum).whisker k (List.replicate a s) []
          (dividedIdempotentDiagram k sl2RootDatum s' b)) ∈
      (presentation sl2RootDatum P).relations n
        (List.replicate a s ++ List.replicate b s') (List.replicate a s ++ List.replicate b s') :=
    smul_mem_relations_of_smul_id_dividedPower h' h hc
  rw [← hn] at hrel
  let ι : k →+* FractionRing (Polynomial k) := algebraMap k _
  have hι : Function.Injective ι := by
    rw [show ι = (algebraMap (Polynomial k) _).comp Polynomial.C from
      IsScalarTower.algebraMap_eq k (Polynomial k) _]
    exact (IsFractionRing.injective (Polynomial k) _).comp Polynomial.C_injective
  refine (map_eq_zero_iff ι hι).1 (algebraMap_eq_zero_of_smul_mem_relations
    (K := FractionRing (Polynomial k)) P
    (x := fun j : Fin N => algebraMap (Polynomial k) _ (Polynomial.X ^ (j : ℕ)))
    (fun i j e => Fin.ext (by
      simpa using congrArg Polynomial.natDegree (IsFractionRing.injective (Polynomial k) _ e)))
    s s' hq
    (fun r hr => ?_) hrel)
  have hw := hr.weight_region
  have hT : (region S (List.replicate b s') r).card ≤ S.card + b ∧
      S.card ≤ (region S (List.replicate b s') r).card + b := by
    rcases s' with i | i <;> simp at hw <;> omega
  obtain ⟨p, hp', -, -⟩ := exists_isState_replicate (N := N) s (m := a)
    (region S (List.replicate b s') r) (hp _ hT.1 hT.2).1 (hp _ hT.1 hT.2).2
  exact ⟨p, hp'⟩

/-- No nonzero multiple of the identity of `E^(a) F^(b) 1_n` vanishes over a domain. -/
theorem eq_zero_of_smul_id_divEF (h : n + 2 * a - 2 * b = mu) {c : k}
    (hc : c • 𝟙 (divEF P a b h) = 0) : c = 0 :=
  eq_zero_of_smul_id_hcomp _ _ hc (M := n.natAbs + n.natAbs + a + b)
    (N := (2 * ((n.natAbs + n.natAbs + a + b : ℕ) : ℤ) - n).toNat) (by omega) (by omega)
    nofun (fun _ _ => by omega)
    fun T h₁ h₂ => ⟨fun _ _ => by omega, nofun⟩

/-- No nonzero multiple of the identity of `F^(b) E^(a) 1_n` vanishes over a domain. -/
theorem eq_zero_of_smul_id_divFE (h : n + 2 * a - 2 * b = mu) {c : k}
    (hc : c • 𝟙 (divFE P a b h) = 0) : c = 0 :=
  eq_zero_of_smul_id_hcomp _ _ hc (M := n.natAbs + n.natAbs + a + b)
    (N := (2 * ((n.natAbs + n.natAbs + a + b : ℕ) : ℤ) - n).toNat) (by omega) (by omega)
    (fun _ _ => by omega) nofun
    fun T h₁ h₂ => ⟨nofun, fun _ _ => by omega⟩

end CategorifiedQuantumGroup

end Canon
