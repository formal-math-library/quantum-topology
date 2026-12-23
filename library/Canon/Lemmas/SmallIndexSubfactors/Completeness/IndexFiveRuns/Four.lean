import Canon.Lemmas.SmallIndexSubfactors.Completeness.WeightDead

/-!
# The search from 4 chain edges at index five: states and refutations

The representatives of the states that the search meets, by depth, and the refutations of those
that the linear facts about their weights exclude.
-/

namespace SmallIndexSubfactors

open Enumeration

/-- The states met by the search from 4 chain edges, up to relabelling, without the chain. -/
def fiveBranchesFour : List (List LevelUnits) := [
  [.odd [([1], [1]), ([1], [1])]],
  [.odd [([1], [1]), ([1], [1]), ([1], [1])]],
  [.odd [([1], [1]), ([1], [1])], .even [Sum.inl [1,1]] [Sum.inl [1,1]]],
  [.odd [([1], [1]), ([1], [1])],
   .even [Sum.inl [1,1]] [Sum.inr ([0,1], [1,0]), Sum.inl [1,0], Sum.inl [0,1]]],
  [.odd [([1], [1]), ([1], [1])],
   .even [Sum.inr ([0,1], [1,0]), Sum.inl [1,0]] [Sum.inr ([0,1], [1,0]), Sum.inl [1,0]]],
  [.odd [([1], [1]), ([1], [1])],
   .even [Sum.inr ([0,1], [1,0]), Sum.inl [1,0], Sum.inl [0,1]] [Sum.inl [1,1]]],
  [.odd [([1], [1]), ([1], [1])],
   .even [Sum.inr ([0,1], [1,0]), Sum.inl [1,0], Sum.inl [0,1]] [Sum.inr ([0,1], [1,0]),
     Sum.inl [1,0], Sum.inl [0,1]]],
  [.odd [([1], [1]), ([1], [1])],
   .even [Sum.inr ([0,1], [1,0]), Sum.inl [1,0]] [Sum.inr ([0,1], [1,0]), Sum.inl [1,0]],
   .odd [([1,0,0], [1,0,0]), ([1,0,0], [0,0,1]), ([0,1,0], [0,1,0]), ([0,0,1], [1,0,0])]],
  [.odd [([1], [1]), ([1], [1])],
   .even [Sum.inr ([0,1], [1,0]), Sum.inl [1,0]] [Sum.inr ([0,1], [1,0]), Sum.inl [1,0]],
   .odd [([1,0,0], [0,0,1]), ([0,0,1], [1,0,0]), ([0,0,1], [0,0,1])]],
  [.odd [([1], [1]), ([1], [1])],
   .even [Sum.inr ([0,1], [1,0]), Sum.inl [1,0]] [Sum.inr ([0,1], [1,0]), Sum.inl [1,0]],
   .odd [([1,0,0], [0,0,1]), ([0,0,1], [1,0,0])]]
]

/-- The refutations by weights of these states, each with its state. -/
def fiveRefutationsFour : List (List LevelUnits × WeightCertificate) := [
  ([.odd [([1], [1]), ([1], [1])],
    .even [Sum.inr ([0,1], [1,0]), Sum.inl [1,0]] [Sum.inr ([0,1], [1,0]), Sum.inl [1,0]],
    .odd [([1,0,0], [0,0,1]), ([0,0,1], [1,0,0])]],
   ⟨[],
    some (.cert
        [(0, ⟨241737890, 76512270⟩), (3, ⟨276823980, 174923172⟩), (8, ⟨276823980, 174923172⟩),
         (10, ⟨333982030, 149361306⟩), (12, ⟨298895940, 50950404⟩), (14, ⟨-22071960, 123972768⟩),
         (16, ⟨149361306, 66796406⟩), (18, ⟨206412250, 92310362⟩), (22, ⟨114208994, -47910⟩),
         (64, ⟨-11035980, 61986384⟩), (65, ⟨103206125, 46155181⟩)])⟩)
]

/-- The states met by the search from 4 chain edges. -/
def fiveStatesFour : List (List LevelUnits) :=
  fiveBranchesFour.map fun t => chainState 4 ++ t

/-- The refutations by weights, by the whole state. -/
def fiveCertificatesFour : List (List LevelUnits × WeightCertificate) :=
  fiveRefutationsFour.map fun e => (chainState 4 ++ e.1, e.2)

end SmallIndexSubfactors
